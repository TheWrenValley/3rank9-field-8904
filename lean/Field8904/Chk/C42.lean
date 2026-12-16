import Field8904.Cert

/-! Block 42 of 81: entries `243·42` to `243·42 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b42_00 : (List.range' (243 * 42 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b42_01 : (List.range' (243 * 42 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b42_02 : (List.range' (243 * 42 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b42_03 : (List.range' (243 * 42 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b42_04 : (List.range' (243 * 42 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b42_05 : (List.range' (243 * 42 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b42_06 : (List.range' (243 * 42 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b42_07 : (List.range' (243 * 42 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b42_08 : (List.range' (243 * 42 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b42_09 : (List.range' (243 * 42 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b42_10 : (List.range' (243 * 42 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b42_11 : (List.range' (243 * 42 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b42_12 : (List.range' (243 * 42 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b42_13 : (List.range' (243 * 42 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b42_14 : (List.range' (243 * 42 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b42_15 : (List.range' (243 * 42 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b42_16 : (List.range' (243 * 42 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b42_17 : (List.range' (243 * 42 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b42_18 : (List.range' (243 * 42 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b42_19 : (List.range' (243 * 42 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b42_20 : (List.range' (243 * 42 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b42_21 : (List.range' (243 * 42 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b42_22 : (List.range' (243 * 42 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b42_23 : (List.range' (243 * 42 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b42_24 : (List.range' (243 * 42 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b42_25 : (List.range' (243 * 42 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b42_26 : (List.range' (243 * 42 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk42 : (List.range' (243 * 42) 243).all fB = true :=
  all_blocks (243 * 42) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b42_00
    | 1, _ => b42_01
    | 2, _ => b42_02
    | 3, _ => b42_03
    | 4, _ => b42_04
    | 5, _ => b42_05
    | 6, _ => b42_06
    | 7, _ => b42_07
    | 8, _ => b42_08
    | 9, _ => b42_09
    | 10, _ => b42_10
    | 11, _ => b42_11
    | 12, _ => b42_12
    | 13, _ => b42_13
    | 14, _ => b42_14
    | 15, _ => b42_15
    | 16, _ => b42_16
    | 17, _ => b42_17
    | 18, _ => b42_18
    | 19, _ => b42_19
    | 20, _ => b42_20
    | 21, _ => b42_21
    | 22, _ => b42_22
    | 23, _ => b42_23
    | 24, _ => b42_24
    | 25, _ => b42_25
    | 26, _ => b42_26
    | n + 27, h => absurd h (by omega)

end Field8904
