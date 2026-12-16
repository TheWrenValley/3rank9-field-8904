import Field8904.Ring

/-! # Computation: ideal arithmetic in `R`, producing certificates

Nothing in this file is trusted. It only *finds* candidate data (reduced ideals, multipliers,
and coefficients expressing one generator in terms of others). Every candidate is then checked by
`memB` (an exact identity in `R`), and only the check is used in the proofs (`Sound.lean`). -/

namespace Field8904

/-- Lattice vector with its coefficient vector over the input generators. -/
abbrev V := (ℤ × ℤ) × List ℤ

def lc (s : ℤ) (u : List ℤ) (t : ℤ) (v : List ℤ) : List ℤ := List.zipWith (fun p q => s * p + t * q) u v

def unitVec (n i : ℕ) : List ℤ := (List.range n).map fun j => if j = i then 1 else 0

/-- Hermite-style reduction of a list of vectors of `ℤ²`: returns a vector `(x, g)` with `g` the gcd
of the second coordinates, and a vector `(A, 0)`, each with its coefficients. -/
def hnf (vs : List (ℤ × ℤ)) : Option (V × V) :=
  let n := vs.length
  let cur : List V := (List.range n).zip vs |>.map fun (i, v) => (v, unitVec n i)
  match cur with
  | [] => none
  | first :: others =>
    let step : V × List V → V → V × List V := fun (acc, rest) (v, co) =>
      let (a, ca) := acc
      let g : ℤ := Int.gcd a.2 v.2
      if g = 0 then (acc, (v, co) :: rest) else
      let s := Int.gcdA a.2 v.2
      let t := Int.gcdB a.2 v.2
      let na : V := ((s * a.1 + t * v.1, g), lc s ca t co)
      let p1 := v.2 / g
      let p2 := a.2 / g
      let o : V := ((p1 * a.1 - p2 * v.1, 0), lc p1 ca (-p2) co)
      (na, o :: rest)
    let (acc, rest) := others.foldl step (first, [])
    let acc : V := if acc.1.2 < 0 then ((-acc.1.1, -acc.1.2), acc.2.map (- ·)) else acc
    match rest with
    | [] => some (acc, ((0, 0), unitVec n n))
    | r0 :: rs =>
      let re := rs.foldl (fun (re : V) (w : V) =>
        let g : ℤ := Int.gcd re.1.1 w.1.1
        ((g, 0), lc (Int.gcdA re.1.1 w.1.1) re.2 (Int.gcdB re.1.1 w.1.1) w.2)) r0
      let re : V := if re.1.1 < 0 then ((-re.1.1, 0), re.2.map (- ·)) else re
      some (acc, re)

def ω : R := ⟨0, 1⟩
def toR (v : ℤ × ℤ) : R := ⟨v.1, v.2⟩
def ofR (x : R) : ℤ × ℤ := (x.re, x.im)

/-- `lin rs gs = Σ rs[j] * gs[j]`. -/
def lin : List R → List R → R
  | r :: rs, g :: gs => r * g + lin rs gs
  | _, _ => 0

/-- Find `rs` with `x = Σ rs[j] * gs[j]` (untrusted). -/
def solve (x : R) (gs : List R) : Option (List R) := do
  let vs := gs.flatMap fun g => [ofR g, ofR (g * ω)]
  let (wi, wr) ← hnf vs
  if wi.1.2 = 0 then none else
  if x.im % wi.1.2 ≠ 0 then none else
  let q := x.im / wi.1.2
  let X2 := x.re - q * wi.1.1
  let q2 ← if wr.1.1 = 0 then (if X2 = 0 then some 0 else none)
    else if X2 % wr.1.1 ≠ 0 then none else some (X2 / wr.1.1)
  let n := lc q wi.2 q2 wr.2
  some ((List.range gs.length).map fun j => ⟨n.getD (2 * j) 0, n.getD (2 * j + 1) 0⟩)

/-- **The only check that matters**: `x` is an `R`-combination of `gs`, verified exactly. -/
def memB (x : R) (gs : List R) : Bool :=
  match solve x gs with
  | some rs => lin rs gs == x
  | none => false

/-- Generators of the ideal `a ℤ + (t + ω) ℤ` (it is an ideal when `a ∣ N(t + ω)`). -/
def gensI (I : ℤ × ℤ) : List R := [⟨I.1, 0⟩, ⟨I.2, 1⟩]

def prodL (l₁ l₂ : List R) : List R := l₁.flatMap fun u => l₂.map (u * ·)

def nrm (t : ℤ) : ℤ := t * t + t - a6

def normt (a t : ℤ) : ℤ :=
  let b := -(2 * t + 1)
  let r := b % (2 * a)
  let r' := if r > a then r - 2 * a else r
  Int.neg (r' + 1) / 2

/-- Reduce `(a, t)`; returns `(a', t', β, γ)` with `(β)·I(a,t) = (γ)·I(a',t')` (to be checked). -/
def reduceRel : ℕ → ℤ × ℤ → R → ℤ → (ℤ × ℤ) × R × ℤ
  | 0, I, β, γ => (I, β, γ)
  | fuel + 1, (a, t), β, γ =>
    let t := normt a t
    let c' := nrm t / a
    if a ≤ c' then ((a, t), β, γ) else
    reduceRel fuel (c', -t - 1) (β * ⟨t + 1, -1⟩) (γ * a)

/-- Compose and reduce; returns `(J', β, γ)` meant to satisfy `(β)·J·I = (γ)·J'`. -/
def compose (J I : ℤ × ℤ) : (ℤ × ℤ) × R × ℤ :=
  match hnf ((prodL (gensI J) (gensI I)).flatMap fun g => [ofR g, ofR (g * ω)]) with
  | none => ((0, 0), 0, 0)
  | some (wi, wr) =>
    let G := wi.1.2
    if G = 0 then ((0, 0), 0, 0) else
    let (J', β, γ) := reduceRel 200 (wr.1.1 / G, wi.1.1 / G) 1 1
    (J', β, G * γ)

/-- Check `(β)·J·I = (γ)·J'` as an equality of ideals, by mutual membership of generators. -/
def relB (J I J' : ℤ × ℤ) (β : R) (γ : ℤ) : Bool :=
  let L := prodL [β] (prodL (gensI J) (gensI I))
  let Rr := prodL [⟨γ, 0⟩] (gensI J')
  β != 0 && γ != 0 && L.all (memB · Rr) && Rr.all (memB · L)

end Field8904
