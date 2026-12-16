import Field8904.Cert

/-! Block 23 of 81: entries `243·23` to `243·23 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b23_00 : (List.range' (243 * 23 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b23_01 : (List.range' (243 * 23 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b23_02 : (List.range' (243 * 23 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b23_03 : (List.range' (243 * 23 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b23_04 : (List.range' (243 * 23 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b23_05 : (List.range' (243 * 23 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b23_06 : (List.range' (243 * 23 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b23_07 : (List.range' (243 * 23 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b23_08 : (List.range' (243 * 23 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b23_09 : (List.range' (243 * 23 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b23_10 : (List.range' (243 * 23 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b23_11 : (List.range' (243 * 23 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b23_12 : (List.range' (243 * 23 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b23_13 : (List.range' (243 * 23 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b23_14 : (List.range' (243 * 23 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b23_15 : (List.range' (243 * 23 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b23_16 : (List.range' (243 * 23 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b23_17 : (List.range' (243 * 23 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b23_18 : (List.range' (243 * 23 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b23_19 : (List.range' (243 * 23 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b23_20 : (List.range' (243 * 23 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b23_21 : (List.range' (243 * 23 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b23_22 : (List.range' (243 * 23 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b23_23 : (List.range' (243 * 23 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b23_24 : (List.range' (243 * 23 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b23_25 : (List.range' (243 * 23 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b23_26 : (List.range' (243 * 23 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk23 : (List.range' (243 * 23) 243).all fB = true :=
  all_blocks (243 * 23) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b23_00
    | 1, _ => b23_01
    | 2, _ => b23_02
    | 3, _ => b23_03
    | 4, _ => b23_04
    | 5, _ => b23_05
    | 6, _ => b23_06
    | 7, _ => b23_07
    | 8, _ => b23_08
    | 9, _ => b23_09
    | 10, _ => b23_10
    | 11, _ => b23_11
    | 12, _ => b23_12
    | 13, _ => b23_13
    | 14, _ => b23_14
    | 15, _ => b23_15
    | 16, _ => b23_16
    | 17, _ => b23_17
    | 18, _ => b23_18
    | 19, _ => b23_19
    | 20, _ => b23_20
    | 21, _ => b23_21
    | 22, _ => b23_22
    | 23, _ => b23_23
    | 24, _ => b23_24
    | 25, _ => b23_25
    | 26, _ => b23_26
    | n + 27, h => absurd h (by omega)

end Field8904
