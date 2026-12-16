import Field8904.Cert

/-! Block 22 of 81: entries `243·22` to `243·22 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b22_00 : (List.range' (243 * 22 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b22_01 : (List.range' (243 * 22 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b22_02 : (List.range' (243 * 22 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b22_03 : (List.range' (243 * 22 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b22_04 : (List.range' (243 * 22 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b22_05 : (List.range' (243 * 22 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b22_06 : (List.range' (243 * 22 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b22_07 : (List.range' (243 * 22 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b22_08 : (List.range' (243 * 22 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b22_09 : (List.range' (243 * 22 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b22_10 : (List.range' (243 * 22 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b22_11 : (List.range' (243 * 22 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b22_12 : (List.range' (243 * 22 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b22_13 : (List.range' (243 * 22 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b22_14 : (List.range' (243 * 22 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b22_15 : (List.range' (243 * 22 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b22_16 : (List.range' (243 * 22 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b22_17 : (List.range' (243 * 22 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b22_18 : (List.range' (243 * 22 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b22_19 : (List.range' (243 * 22 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b22_20 : (List.range' (243 * 22 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b22_21 : (List.range' (243 * 22 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b22_22 : (List.range' (243 * 22 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b22_23 : (List.range' (243 * 22 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b22_24 : (List.range' (243 * 22 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b22_25 : (List.range' (243 * 22 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b22_26 : (List.range' (243 * 22 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk22 : (List.range' (243 * 22) 243).all fB = true :=
  all_blocks (243 * 22) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b22_00
    | 1, _ => b22_01
    | 2, _ => b22_02
    | 3, _ => b22_03
    | 4, _ => b22_04
    | 5, _ => b22_05
    | 6, _ => b22_06
    | 7, _ => b22_07
    | 8, _ => b22_08
    | 9, _ => b22_09
    | 10, _ => b22_10
    | 11, _ => b22_11
    | 12, _ => b22_12
    | 13, _ => b22_13
    | 14, _ => b22_14
    | 15, _ => b22_15
    | 16, _ => b22_16
    | 17, _ => b22_17
    | 18, _ => b22_18
    | 19, _ => b22_19
    | 20, _ => b22_20
    | 21, _ => b22_21
    | 22, _ => b22_22
    | 23, _ => b22_23
    | 24, _ => b22_24
    | 25, _ => b22_25
    | 26, _ => b22_26
    | n + 27, h => absurd h (by omega)

end Field8904
