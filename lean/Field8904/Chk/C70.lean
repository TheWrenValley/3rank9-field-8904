import Field8904.Cert

/-! Block 70 of 81: entries `243·70` to `243·70 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b70_00 : (List.range' (243 * 70 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b70_01 : (List.range' (243 * 70 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b70_02 : (List.range' (243 * 70 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b70_03 : (List.range' (243 * 70 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b70_04 : (List.range' (243 * 70 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b70_05 : (List.range' (243 * 70 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b70_06 : (List.range' (243 * 70 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b70_07 : (List.range' (243 * 70 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b70_08 : (List.range' (243 * 70 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b70_09 : (List.range' (243 * 70 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b70_10 : (List.range' (243 * 70 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b70_11 : (List.range' (243 * 70 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b70_12 : (List.range' (243 * 70 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b70_13 : (List.range' (243 * 70 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b70_14 : (List.range' (243 * 70 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b70_15 : (List.range' (243 * 70 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b70_16 : (List.range' (243 * 70 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b70_17 : (List.range' (243 * 70 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b70_18 : (List.range' (243 * 70 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b70_19 : (List.range' (243 * 70 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b70_20 : (List.range' (243 * 70 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b70_21 : (List.range' (243 * 70 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b70_22 : (List.range' (243 * 70 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b70_23 : (List.range' (243 * 70 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b70_24 : (List.range' (243 * 70 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b70_25 : (List.range' (243 * 70 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b70_26 : (List.range' (243 * 70 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk70 : (List.range' (243 * 70) 243).all fB = true :=
  all_blocks (243 * 70) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b70_00
    | 1, _ => b70_01
    | 2, _ => b70_02
    | 3, _ => b70_03
    | 4, _ => b70_04
    | 5, _ => b70_05
    | 6, _ => b70_06
    | 7, _ => b70_07
    | 8, _ => b70_08
    | 9, _ => b70_09
    | 10, _ => b70_10
    | 11, _ => b70_11
    | 12, _ => b70_12
    | 13, _ => b70_13
    | 14, _ => b70_14
    | 15, _ => b70_15
    | 16, _ => b70_16
    | 17, _ => b70_17
    | 18, _ => b70_18
    | 19, _ => b70_19
    | 20, _ => b70_20
    | 21, _ => b70_21
    | 22, _ => b70_22
    | 23, _ => b70_23
    | 24, _ => b70_24
    | 25, _ => b70_25
    | 26, _ => b70_26
    | n + 27, h => absurd h (by omega)

end Field8904
