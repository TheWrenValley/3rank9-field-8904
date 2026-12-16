import Field8904.Cert

/-! Block 65 of 81: entries `243·65` to `243·65 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b65_00 : (List.range' (243 * 65 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b65_01 : (List.range' (243 * 65 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b65_02 : (List.range' (243 * 65 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b65_03 : (List.range' (243 * 65 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b65_04 : (List.range' (243 * 65 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b65_05 : (List.range' (243 * 65 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b65_06 : (List.range' (243 * 65 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b65_07 : (List.range' (243 * 65 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b65_08 : (List.range' (243 * 65 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b65_09 : (List.range' (243 * 65 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b65_10 : (List.range' (243 * 65 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b65_11 : (List.range' (243 * 65 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b65_12 : (List.range' (243 * 65 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b65_13 : (List.range' (243 * 65 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b65_14 : (List.range' (243 * 65 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b65_15 : (List.range' (243 * 65 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b65_16 : (List.range' (243 * 65 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b65_17 : (List.range' (243 * 65 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b65_18 : (List.range' (243 * 65 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b65_19 : (List.range' (243 * 65 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b65_20 : (List.range' (243 * 65 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b65_21 : (List.range' (243 * 65 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b65_22 : (List.range' (243 * 65 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b65_23 : (List.range' (243 * 65 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b65_24 : (List.range' (243 * 65 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b65_25 : (List.range' (243 * 65 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b65_26 : (List.range' (243 * 65 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk65 : (List.range' (243 * 65) 243).all fB = true :=
  all_blocks (243 * 65) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b65_00
    | 1, _ => b65_01
    | 2, _ => b65_02
    | 3, _ => b65_03
    | 4, _ => b65_04
    | 5, _ => b65_05
    | 6, _ => b65_06
    | 7, _ => b65_07
    | 8, _ => b65_08
    | 9, _ => b65_09
    | 10, _ => b65_10
    | 11, _ => b65_11
    | 12, _ => b65_12
    | 13, _ => b65_13
    | 14, _ => b65_14
    | 15, _ => b65_15
    | 16, _ => b65_16
    | 17, _ => b65_17
    | 18, _ => b65_18
    | 19, _ => b65_19
    | 20, _ => b65_20
    | 21, _ => b65_21
    | 22, _ => b65_22
    | 23, _ => b65_23
    | 24, _ => b65_24
    | 25, _ => b65_25
    | 26, _ => b65_26
    | n + 27, h => absurd h (by omega)

end Field8904
