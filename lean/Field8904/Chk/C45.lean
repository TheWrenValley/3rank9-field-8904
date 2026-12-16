import Field8904.Cert

/-! Block 45 of 81: entries `243·45` to `243·45 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b45_00 : (List.range' (243 * 45 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b45_01 : (List.range' (243 * 45 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b45_02 : (List.range' (243 * 45 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b45_03 : (List.range' (243 * 45 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b45_04 : (List.range' (243 * 45 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b45_05 : (List.range' (243 * 45 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b45_06 : (List.range' (243 * 45 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b45_07 : (List.range' (243 * 45 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b45_08 : (List.range' (243 * 45 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b45_09 : (List.range' (243 * 45 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b45_10 : (List.range' (243 * 45 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b45_11 : (List.range' (243 * 45 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b45_12 : (List.range' (243 * 45 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b45_13 : (List.range' (243 * 45 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b45_14 : (List.range' (243 * 45 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b45_15 : (List.range' (243 * 45 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b45_16 : (List.range' (243 * 45 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b45_17 : (List.range' (243 * 45 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b45_18 : (List.range' (243 * 45 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b45_19 : (List.range' (243 * 45 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b45_20 : (List.range' (243 * 45 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b45_21 : (List.range' (243 * 45 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b45_22 : (List.range' (243 * 45 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b45_23 : (List.range' (243 * 45 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b45_24 : (List.range' (243 * 45 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b45_25 : (List.range' (243 * 45 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b45_26 : (List.range' (243 * 45 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk45 : (List.range' (243 * 45) 243).all fB = true :=
  all_blocks (243 * 45) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b45_00
    | 1, _ => b45_01
    | 2, _ => b45_02
    | 3, _ => b45_03
    | 4, _ => b45_04
    | 5, _ => b45_05
    | 6, _ => b45_06
    | 7, _ => b45_07
    | 8, _ => b45_08
    | 9, _ => b45_09
    | 10, _ => b45_10
    | 11, _ => b45_11
    | 12, _ => b45_12
    | 13, _ => b45_13
    | 14, _ => b45_14
    | 15, _ => b45_15
    | 16, _ => b45_16
    | 17, _ => b45_17
    | 18, _ => b45_18
    | 19, _ => b45_19
    | 20, _ => b45_20
    | 21, _ => b45_21
    | 22, _ => b45_22
    | 23, _ => b45_23
    | 24, _ => b45_24
    | 25, _ => b45_25
    | 26, _ => b45_26
    | n + 27, h => absurd h (by omega)

end Field8904
