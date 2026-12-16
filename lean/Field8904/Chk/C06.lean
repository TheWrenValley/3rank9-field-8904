import Field8904.Cert

/-! Block 6 of 81: entries `243·6` to `243·6 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b06_00 : (List.range' (243 * 6 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b06_01 : (List.range' (243 * 6 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b06_02 : (List.range' (243 * 6 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b06_03 : (List.range' (243 * 6 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b06_04 : (List.range' (243 * 6 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b06_05 : (List.range' (243 * 6 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b06_06 : (List.range' (243 * 6 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b06_07 : (List.range' (243 * 6 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b06_08 : (List.range' (243 * 6 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b06_09 : (List.range' (243 * 6 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b06_10 : (List.range' (243 * 6 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b06_11 : (List.range' (243 * 6 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b06_12 : (List.range' (243 * 6 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b06_13 : (List.range' (243 * 6 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b06_14 : (List.range' (243 * 6 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b06_15 : (List.range' (243 * 6 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b06_16 : (List.range' (243 * 6 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b06_17 : (List.range' (243 * 6 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b06_18 : (List.range' (243 * 6 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b06_19 : (List.range' (243 * 6 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b06_20 : (List.range' (243 * 6 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b06_21 : (List.range' (243 * 6 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b06_22 : (List.range' (243 * 6 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b06_23 : (List.range' (243 * 6 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b06_24 : (List.range' (243 * 6 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b06_25 : (List.range' (243 * 6 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b06_26 : (List.range' (243 * 6 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk06 : (List.range' (243 * 6) 243).all fB = true :=
  all_blocks (243 * 6) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b06_00
    | 1, _ => b06_01
    | 2, _ => b06_02
    | 3, _ => b06_03
    | 4, _ => b06_04
    | 5, _ => b06_05
    | 6, _ => b06_06
    | 7, _ => b06_07
    | 8, _ => b06_08
    | 9, _ => b06_09
    | 10, _ => b06_10
    | 11, _ => b06_11
    | 12, _ => b06_12
    | 13, _ => b06_13
    | 14, _ => b06_14
    | 15, _ => b06_15
    | 16, _ => b06_16
    | 17, _ => b06_17
    | 18, _ => b06_18
    | 19, _ => b06_19
    | 20, _ => b06_20
    | 21, _ => b06_21
    | 22, _ => b06_22
    | 23, _ => b06_23
    | 24, _ => b06_24
    | 25, _ => b06_25
    | 26, _ => b06_26
    | n + 27, h => absurd h (by omega)

end Field8904
