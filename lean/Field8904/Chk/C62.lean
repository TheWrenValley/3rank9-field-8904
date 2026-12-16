import Field8904.Cert

/-! Block 62 of 81: entries `243·62` to `243·62 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b62_00 : (List.range' (243 * 62 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b62_01 : (List.range' (243 * 62 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b62_02 : (List.range' (243 * 62 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b62_03 : (List.range' (243 * 62 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b62_04 : (List.range' (243 * 62 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b62_05 : (List.range' (243 * 62 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b62_06 : (List.range' (243 * 62 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b62_07 : (List.range' (243 * 62 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b62_08 : (List.range' (243 * 62 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b62_09 : (List.range' (243 * 62 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b62_10 : (List.range' (243 * 62 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b62_11 : (List.range' (243 * 62 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b62_12 : (List.range' (243 * 62 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b62_13 : (List.range' (243 * 62 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b62_14 : (List.range' (243 * 62 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b62_15 : (List.range' (243 * 62 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b62_16 : (List.range' (243 * 62 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b62_17 : (List.range' (243 * 62 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b62_18 : (List.range' (243 * 62 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b62_19 : (List.range' (243 * 62 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b62_20 : (List.range' (243 * 62 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b62_21 : (List.range' (243 * 62 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b62_22 : (List.range' (243 * 62 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b62_23 : (List.range' (243 * 62 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b62_24 : (List.range' (243 * 62 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b62_25 : (List.range' (243 * 62 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b62_26 : (List.range' (243 * 62 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk62 : (List.range' (243 * 62) 243).all fB = true :=
  all_blocks (243 * 62) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b62_00
    | 1, _ => b62_01
    | 2, _ => b62_02
    | 3, _ => b62_03
    | 4, _ => b62_04
    | 5, _ => b62_05
    | 6, _ => b62_06
    | 7, _ => b62_07
    | 8, _ => b62_08
    | 9, _ => b62_09
    | 10, _ => b62_10
    | 11, _ => b62_11
    | 12, _ => b62_12
    | 13, _ => b62_13
    | 14, _ => b62_14
    | 15, _ => b62_15
    | 16, _ => b62_16
    | 17, _ => b62_17
    | 18, _ => b62_18
    | 19, _ => b62_19
    | 20, _ => b62_20
    | 21, _ => b62_21
    | 22, _ => b62_22
    | 23, _ => b62_23
    | 24, _ => b62_24
    | 25, _ => b62_25
    | 26, _ => b62_26
    | n + 27, h => absurd h (by omega)

end Field8904
