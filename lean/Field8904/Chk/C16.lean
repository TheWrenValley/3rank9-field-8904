import Field8904.Cert

/-! Block 16 of 81: entries `243·16` to `243·16 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b16_00 : (List.range' (243 * 16 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b16_01 : (List.range' (243 * 16 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b16_02 : (List.range' (243 * 16 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b16_03 : (List.range' (243 * 16 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b16_04 : (List.range' (243 * 16 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b16_05 : (List.range' (243 * 16 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b16_06 : (List.range' (243 * 16 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b16_07 : (List.range' (243 * 16 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b16_08 : (List.range' (243 * 16 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b16_09 : (List.range' (243 * 16 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b16_10 : (List.range' (243 * 16 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b16_11 : (List.range' (243 * 16 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b16_12 : (List.range' (243 * 16 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b16_13 : (List.range' (243 * 16 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b16_14 : (List.range' (243 * 16 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b16_15 : (List.range' (243 * 16 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b16_16 : (List.range' (243 * 16 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b16_17 : (List.range' (243 * 16 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b16_18 : (List.range' (243 * 16 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b16_19 : (List.range' (243 * 16 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b16_20 : (List.range' (243 * 16 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b16_21 : (List.range' (243 * 16 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b16_22 : (List.range' (243 * 16 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b16_23 : (List.range' (243 * 16 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b16_24 : (List.range' (243 * 16 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b16_25 : (List.range' (243 * 16 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b16_26 : (List.range' (243 * 16 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk16 : (List.range' (243 * 16) 243).all fB = true :=
  all_blocks (243 * 16) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b16_00
    | 1, _ => b16_01
    | 2, _ => b16_02
    | 3, _ => b16_03
    | 4, _ => b16_04
    | 5, _ => b16_05
    | 6, _ => b16_06
    | 7, _ => b16_07
    | 8, _ => b16_08
    | 9, _ => b16_09
    | 10, _ => b16_10
    | 11, _ => b16_11
    | 12, _ => b16_12
    | 13, _ => b16_13
    | 14, _ => b16_14
    | 15, _ => b16_15
    | 16, _ => b16_16
    | 17, _ => b16_17
    | 18, _ => b16_18
    | 19, _ => b16_19
    | 20, _ => b16_20
    | 21, _ => b16_21
    | 22, _ => b16_22
    | 23, _ => b16_23
    | 24, _ => b16_24
    | 25, _ => b16_25
    | 26, _ => b16_26
    | n + 27, h => absurd h (by omega)

end Field8904
