import Field8904.Cert

/-! Block 72 of 81: entries `243·72` to `243·72 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b72_00 : (List.range' (243 * 72 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b72_01 : (List.range' (243 * 72 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b72_02 : (List.range' (243 * 72 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b72_03 : (List.range' (243 * 72 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b72_04 : (List.range' (243 * 72 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b72_05 : (List.range' (243 * 72 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b72_06 : (List.range' (243 * 72 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b72_07 : (List.range' (243 * 72 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b72_08 : (List.range' (243 * 72 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b72_09 : (List.range' (243 * 72 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b72_10 : (List.range' (243 * 72 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b72_11 : (List.range' (243 * 72 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b72_12 : (List.range' (243 * 72 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b72_13 : (List.range' (243 * 72 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b72_14 : (List.range' (243 * 72 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b72_15 : (List.range' (243 * 72 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b72_16 : (List.range' (243 * 72 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b72_17 : (List.range' (243 * 72 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b72_18 : (List.range' (243 * 72 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b72_19 : (List.range' (243 * 72 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b72_20 : (List.range' (243 * 72 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b72_21 : (List.range' (243 * 72 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b72_22 : (List.range' (243 * 72 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b72_23 : (List.range' (243 * 72 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b72_24 : (List.range' (243 * 72 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b72_25 : (List.range' (243 * 72 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b72_26 : (List.range' (243 * 72 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk72 : (List.range' (243 * 72) 243).all fB = true :=
  all_blocks (243 * 72) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b72_00
    | 1, _ => b72_01
    | 2, _ => b72_02
    | 3, _ => b72_03
    | 4, _ => b72_04
    | 5, _ => b72_05
    | 6, _ => b72_06
    | 7, _ => b72_07
    | 8, _ => b72_08
    | 9, _ => b72_09
    | 10, _ => b72_10
    | 11, _ => b72_11
    | 12, _ => b72_12
    | 13, _ => b72_13
    | 14, _ => b72_14
    | 15, _ => b72_15
    | 16, _ => b72_16
    | 17, _ => b72_17
    | 18, _ => b72_18
    | 19, _ => b72_19
    | 20, _ => b72_20
    | 21, _ => b72_21
    | 22, _ => b72_22
    | 23, _ => b72_23
    | 24, _ => b72_24
    | 25, _ => b72_25
    | 26, _ => b72_26
    | n + 27, h => absurd h (by omega)

end Field8904
