import Field8904.Cert

/-! Block 53 of 81: entries `243·53` to `243·53 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b53_00 : (List.range' (243 * 53 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b53_01 : (List.range' (243 * 53 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b53_02 : (List.range' (243 * 53 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b53_03 : (List.range' (243 * 53 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b53_04 : (List.range' (243 * 53 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b53_05 : (List.range' (243 * 53 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b53_06 : (List.range' (243 * 53 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b53_07 : (List.range' (243 * 53 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b53_08 : (List.range' (243 * 53 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b53_09 : (List.range' (243 * 53 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b53_10 : (List.range' (243 * 53 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b53_11 : (List.range' (243 * 53 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b53_12 : (List.range' (243 * 53 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b53_13 : (List.range' (243 * 53 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b53_14 : (List.range' (243 * 53 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b53_15 : (List.range' (243 * 53 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b53_16 : (List.range' (243 * 53 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b53_17 : (List.range' (243 * 53 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b53_18 : (List.range' (243 * 53 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b53_19 : (List.range' (243 * 53 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b53_20 : (List.range' (243 * 53 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b53_21 : (List.range' (243 * 53 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b53_22 : (List.range' (243 * 53 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b53_23 : (List.range' (243 * 53 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b53_24 : (List.range' (243 * 53 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b53_25 : (List.range' (243 * 53 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b53_26 : (List.range' (243 * 53 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk53 : (List.range' (243 * 53) 243).all fB = true :=
  all_blocks (243 * 53) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b53_00
    | 1, _ => b53_01
    | 2, _ => b53_02
    | 3, _ => b53_03
    | 4, _ => b53_04
    | 5, _ => b53_05
    | 6, _ => b53_06
    | 7, _ => b53_07
    | 8, _ => b53_08
    | 9, _ => b53_09
    | 10, _ => b53_10
    | 11, _ => b53_11
    | 12, _ => b53_12
    | 13, _ => b53_13
    | 14, _ => b53_14
    | 15, _ => b53_15
    | 16, _ => b53_16
    | 17, _ => b53_17
    | 18, _ => b53_18
    | 19, _ => b53_19
    | 20, _ => b53_20
    | 21, _ => b53_21
    | 22, _ => b53_22
    | 23, _ => b53_23
    | 24, _ => b53_24
    | 25, _ => b53_25
    | 26, _ => b53_26
    | n + 27, h => absurd h (by omega)

end Field8904
