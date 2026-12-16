import Field8904.TableData
import Mathlib.Tactic.Ring

/-! # The certificate: data, table, and the Boolean checks

`gens` are nine ideals `I(a, t) = a ℤ + (t + ω) ℤ`, one for each of the first nine points of the
curve (`pts`, with `x = m/d²`, `y = n/d³`). `T n` (the table) is, for every `n < 3⁹`, a reduced ideal
`T n` in the class `∏ [gens i] ^ (digit i of n in base 3)`. All checks below are evaluated by the
kernel (`decide +kernel`) in `Main.lean`. -/

namespace Field8904

/-- Nine of the 18 points of #8904, as `(m, n, d)` with `(x, y) = (m/d², n/d³)`. -/
def pts : List (ℤ × ℤ × ℤ) :=
  [(2082247713122, 2408059162827629377, 1),
   (7444258997598, 20231388320274993774, 1),
   (7539821476304, 20625257538367738966, 1),
   (30455560363838, 168064143502204949230, 1),
   (36355525206674, 219200247663637455361, 1),
   (83691413618774, 765632145072654300913, 1),
   (115519088798604, 1241595634630698289641, 1),
   (3052711166977068, 168666399041162744794134, 1),
   (88043132226249, 818075208809482139739, 4)]

/-- The ideal attached to each point: `I(m, t)` with `m ∣ n + (t + 1) d³`. -/
def gens : List (ℤ × ℤ) :=
  [(2082247713122, -67785716916),
   (7444258997598, -6534358947607),
   (7539821476304, -491723383927),
   (30455560363838, -6524023160311),
   (36355525206674, -25403252366788),
   (83691413618774, -78149364586064),
   (115519088798604, -49315055254366),
   (3052711166977068, -1169160153637675),
   (88043132226249, -54944622826762)]

def gen (i : ℕ) : ℤ × ℤ := gens.getD i (1, 0)

/-- **C1 (points part).** Each point lies on `y² + y = x³ + a₆` (cleared of denominators), and
its ideal is `I(m, t)` with `m ∣ n + (t + 1)·d³`. -/
def ptsB : Bool :=
  pts.length == 9 && (List.range 9).all fun i =>
    let (m, n, d) := pts.getD i (0, 0, 0)
    let (a, t) := gen i
    n * n + n * d ^ 3 == m ^ 3 + a6 * d ^ 6 && a == m && (n + (t + 1) * d ^ 3) % m == 0

def digit (i n : ℕ) : ℕ := n / 3 ^ i % 3
/-- Lowest nonzero base-3 digit position. -/
def low (n : ℕ) : ℕ := ((List.range 9).find? fun j => digit j n ≠ 0).getD 0
def parent (n : ℕ) : ℕ := n - 3 ^ low n

def N9 : ℕ := 3 ^ 9

/-- Entry `n` of the table (literal data in `TableData.lean`, 500 entries per block). The
entries are only ever used through the checks below, so how they were produced does not matter. -/
def T (n : ℕ) : ℤ × ℤ := (tabs.getD (n / 500) []).getD (n % 500) (1, 0)

/-- `(β)·T(parent n)·gen(low n) = (γ)·T n`, checked. (Written with projections, not pattern
matching, so that proofs can use it without evaluating the table.) -/
def stepB (n : ℕ) : Bool :=
  relB (T (parent n)) (gen (low n)) (T n) (compose (T (parent n)) (gen (low n))).2.1
    (compose (T (parent n)) (gen (low n))).2.2

/-- The conjugate generators `[k, star (t + ω)]` of `I(k, t)`. -/
def gensC (I : ℤ × ℤ) : List R := [⟨I.1, 0⟩, star (⟨I.2, 1⟩ : R)]

/-- `T n` is not principal: `1 < k`, `4k < |D|`, and `I(k,t)·conj I(k,t) = (k)` (checked). -/
def nonPrinB (n : ℕ) : Bool :=
  decide (1 < (T n).1) && decide (4 * (T n).1 < -D) &&
    (prodL (gensI (T n)) (gensC (T n))).all (memB · [⟨(T n).1, 0⟩]) &&
    memB ⟨(T n).1, 0⟩ (prodL (gensI (T n)) (gensC (T n)))

/-- `gen i ^ 3` is principal: two checked composition steps land on an ideal `I(1, t)`. -/
def cube1 (i : ℕ) := compose (gen i) (gen i)
def cube2 (i : ℕ) := compose (cube1 i).1 (gen i)
def cubeB (i : ℕ) : Bool :=
  relB (gen i) (gen i) (cube1 i).1 (cube1 i).2.1 (cube1 i).2.2 &&
  relB (cube1 i).1 (gen i) (cube2 i).1 (cube2 i).2.1 (cube2 i).2.2 && (cube2 i).1.1 == 1

/-- Digit bookkeeping: the parent of `n` has the same digits except one less at `low n`. -/
def digitsB (n : ℕ) : Bool :=
  low n < 9 && parent n < n && digit (low n) n ≠ 0 && (List.range 9).all fun j =>
    digit j (parent n) + (if j = low n then 1 else 0) == digit j n

/-- The cube of each generating ideal is the explicit principal ideal `(n + d³ ω̄)`, where the
point is `(m/d², n/d³)`; note `N(n + d³ ω) = m³`. -/
def cubeGen (i : ℕ) : R := star (⟨(pts.getD i (0, 0, 0)).2.1, (pts.getD i (0, 0, 0)).2.2 ^ 3⟩ : R)
def cubeEB (i : ℕ) : Bool :=
  (prodL (gensI (gen i)) (prodL (gensI (gen i)) (gensI (gen i)))).all (memB · [cubeGen i]) &&
    memB (cubeGen i) (prodL (gensI (gen i)) (prodL (gensI (gen i)) (gensI (gen i))))

def allB : Bool :=
  ptsB && T 0 == (1, 0) && (tabs.map List.length).sum == N9 && (List.range 9).all cubeEB &&
  (List.range 9).all cubeB &&
  (List.range N9).all fun n => n == 0 || (stepB n && nonPrinB n && digitsB n)

/-- The per-`n` check, as it appears in `allB`. -/
def fB (n : ℕ) : Bool := n == 0 || (stepB n && nonPrinB n && digitsB n)

/-- Gluing: `K` consecutive blocks of length `C` starting at `s`. -/
theorem all_blocks (s C : ℕ) : ∀ K : ℕ, (∀ i < K, (List.range' (s + C * i) C).all fB = true) →
    (List.range' s (C * K)).all fB = true
  | 0, _ => by simp
  | K + 1, h => by
    have ih := all_blocks s C K (fun i hi => h i (by omega))
    have hl := h K (by omega)
    rw [show C * (K + 1) = C * K + C by ring, ← List.range'_append_1]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨ih, hl⟩

end Field8904
