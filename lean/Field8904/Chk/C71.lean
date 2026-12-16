import Field8904.Cert

/-! Block 71 of 81: entries `243·71` to `243·71 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b71_00 : (List.range' (243 * 71 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b71_01 : (List.range' (243 * 71 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b71_02 : (List.range' (243 * 71 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b71_03 : (List.range' (243 * 71 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b71_04 : (List.range' (243 * 71 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b71_05 : (List.range' (243 * 71 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b71_06 : (List.range' (243 * 71 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b71_07 : (List.range' (243 * 71 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b71_08 : (List.range' (243 * 71 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b71_09 : (List.range' (243 * 71 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b71_10 : (List.range' (243 * 71 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b71_11 : (List.range' (243 * 71 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b71_12 : (List.range' (243 * 71 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b71_13 : (List.range' (243 * 71 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b71_14 : (List.range' (243 * 71 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b71_15 : (List.range' (243 * 71 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b71_16 : (List.range' (243 * 71 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b71_17 : (List.range' (243 * 71 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b71_18 : (List.range' (243 * 71 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b71_19 : (List.range' (243 * 71 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b71_20 : (List.range' (243 * 71 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b71_21 : (List.range' (243 * 71 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b71_22 : (List.range' (243 * 71 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b71_23 : (List.range' (243 * 71 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b71_24 : (List.range' (243 * 71 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b71_25 : (List.range' (243 * 71 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b71_26 : (List.range' (243 * 71 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk71 : (List.range' (243 * 71) 243).all fB = true :=
  all_blocks (243 * 71) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b71_00
    | 1, _ => b71_01
    | 2, _ => b71_02
    | 3, _ => b71_03
    | 4, _ => b71_04
    | 5, _ => b71_05
    | 6, _ => b71_06
    | 7, _ => b71_07
    | 8, _ => b71_08
    | 9, _ => b71_09
    | 10, _ => b71_10
    | 11, _ => b71_11
    | 12, _ => b71_12
    | 13, _ => b71_13
    | 14, _ => b71_14
    | 15, _ => b71_15
    | 16, _ => b71_16
    | 17, _ => b71_17
    | 18, _ => b71_18
    | 19, _ => b71_19
    | 20, _ => b71_20
    | 21, _ => b71_21
    | 22, _ => b71_22
    | 23, _ => b71_23
    | 24, _ => b71_24
    | 25, _ => b71_25
    | 26, _ => b71_26
    | n + 27, h => absurd h (by omega)

end Field8904
