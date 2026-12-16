import Field8904.Cert

/-! Block 57 of 81: entries `243·57` to `243·57 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b57_00 : (List.range' (243 * 57 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b57_01 : (List.range' (243 * 57 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b57_02 : (List.range' (243 * 57 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b57_03 : (List.range' (243 * 57 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b57_04 : (List.range' (243 * 57 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b57_05 : (List.range' (243 * 57 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b57_06 : (List.range' (243 * 57 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b57_07 : (List.range' (243 * 57 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b57_08 : (List.range' (243 * 57 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b57_09 : (List.range' (243 * 57 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b57_10 : (List.range' (243 * 57 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b57_11 : (List.range' (243 * 57 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b57_12 : (List.range' (243 * 57 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b57_13 : (List.range' (243 * 57 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b57_14 : (List.range' (243 * 57 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b57_15 : (List.range' (243 * 57 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b57_16 : (List.range' (243 * 57 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b57_17 : (List.range' (243 * 57 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b57_18 : (List.range' (243 * 57 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b57_19 : (List.range' (243 * 57 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b57_20 : (List.range' (243 * 57 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b57_21 : (List.range' (243 * 57 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b57_22 : (List.range' (243 * 57 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b57_23 : (List.range' (243 * 57 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b57_24 : (List.range' (243 * 57 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b57_25 : (List.range' (243 * 57 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b57_26 : (List.range' (243 * 57 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk57 : (List.range' (243 * 57) 243).all fB = true :=
  all_blocks (243 * 57) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b57_00
    | 1, _ => b57_01
    | 2, _ => b57_02
    | 3, _ => b57_03
    | 4, _ => b57_04
    | 5, _ => b57_05
    | 6, _ => b57_06
    | 7, _ => b57_07
    | 8, _ => b57_08
    | 9, _ => b57_09
    | 10, _ => b57_10
    | 11, _ => b57_11
    | 12, _ => b57_12
    | 13, _ => b57_13
    | 14, _ => b57_14
    | 15, _ => b57_15
    | 16, _ => b57_16
    | 17, _ => b57_17
    | 18, _ => b57_18
    | 19, _ => b57_19
    | 20, _ => b57_20
    | 21, _ => b57_21
    | 22, _ => b57_22
    | 23, _ => b57_23
    | 24, _ => b57_24
    | 25, _ => b57_25
    | 26, _ => b57_26
    | n + 27, h => absurd h (by omega)

end Field8904
