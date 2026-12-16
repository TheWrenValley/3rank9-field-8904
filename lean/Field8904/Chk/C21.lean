import Field8904.Cert

/-! Block 21 of 81: entries `243·21` to `243·21 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b21_00 : (List.range' (243 * 21 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b21_01 : (List.range' (243 * 21 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b21_02 : (List.range' (243 * 21 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b21_03 : (List.range' (243 * 21 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b21_04 : (List.range' (243 * 21 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b21_05 : (List.range' (243 * 21 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b21_06 : (List.range' (243 * 21 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b21_07 : (List.range' (243 * 21 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b21_08 : (List.range' (243 * 21 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b21_09 : (List.range' (243 * 21 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b21_10 : (List.range' (243 * 21 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b21_11 : (List.range' (243 * 21 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b21_12 : (List.range' (243 * 21 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b21_13 : (List.range' (243 * 21 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b21_14 : (List.range' (243 * 21 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b21_15 : (List.range' (243 * 21 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b21_16 : (List.range' (243 * 21 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b21_17 : (List.range' (243 * 21 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b21_18 : (List.range' (243 * 21 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b21_19 : (List.range' (243 * 21 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b21_20 : (List.range' (243 * 21 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b21_21 : (List.range' (243 * 21 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b21_22 : (List.range' (243 * 21 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b21_23 : (List.range' (243 * 21 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b21_24 : (List.range' (243 * 21 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b21_25 : (List.range' (243 * 21 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b21_26 : (List.range' (243 * 21 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk21 : (List.range' (243 * 21) 243).all fB = true :=
  all_blocks (243 * 21) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b21_00
    | 1, _ => b21_01
    | 2, _ => b21_02
    | 3, _ => b21_03
    | 4, _ => b21_04
    | 5, _ => b21_05
    | 6, _ => b21_06
    | 7, _ => b21_07
    | 8, _ => b21_08
    | 9, _ => b21_09
    | 10, _ => b21_10
    | 11, _ => b21_11
    | 12, _ => b21_12
    | 13, _ => b21_13
    | 14, _ => b21_14
    | 15, _ => b21_15
    | 16, _ => b21_16
    | 17, _ => b21_17
    | 18, _ => b21_18
    | 19, _ => b21_19
    | 20, _ => b21_20
    | 21, _ => b21_21
    | 22, _ => b21_22
    | 23, _ => b21_23
    | 24, _ => b21_24
    | 25, _ => b21_25
    | 26, _ => b21_26
    | n + 27, h => absurd h (by omega)

end Field8904
