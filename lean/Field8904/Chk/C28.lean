import Field8904.Cert

/-! Block 28 of 81: entries `243·28` to `243·28 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b28_00 : (List.range' (243 * 28 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b28_01 : (List.range' (243 * 28 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b28_02 : (List.range' (243 * 28 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b28_03 : (List.range' (243 * 28 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b28_04 : (List.range' (243 * 28 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b28_05 : (List.range' (243 * 28 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b28_06 : (List.range' (243 * 28 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b28_07 : (List.range' (243 * 28 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b28_08 : (List.range' (243 * 28 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b28_09 : (List.range' (243 * 28 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b28_10 : (List.range' (243 * 28 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b28_11 : (List.range' (243 * 28 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b28_12 : (List.range' (243 * 28 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b28_13 : (List.range' (243 * 28 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b28_14 : (List.range' (243 * 28 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b28_15 : (List.range' (243 * 28 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b28_16 : (List.range' (243 * 28 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b28_17 : (List.range' (243 * 28 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b28_18 : (List.range' (243 * 28 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b28_19 : (List.range' (243 * 28 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b28_20 : (List.range' (243 * 28 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b28_21 : (List.range' (243 * 28 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b28_22 : (List.range' (243 * 28 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b28_23 : (List.range' (243 * 28 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b28_24 : (List.range' (243 * 28 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b28_25 : (List.range' (243 * 28 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b28_26 : (List.range' (243 * 28 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk28 : (List.range' (243 * 28) 243).all fB = true :=
  all_blocks (243 * 28) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b28_00
    | 1, _ => b28_01
    | 2, _ => b28_02
    | 3, _ => b28_03
    | 4, _ => b28_04
    | 5, _ => b28_05
    | 6, _ => b28_06
    | 7, _ => b28_07
    | 8, _ => b28_08
    | 9, _ => b28_09
    | 10, _ => b28_10
    | 11, _ => b28_11
    | 12, _ => b28_12
    | 13, _ => b28_13
    | 14, _ => b28_14
    | 15, _ => b28_15
    | 16, _ => b28_16
    | 17, _ => b28_17
    | 18, _ => b28_18
    | 19, _ => b28_19
    | 20, _ => b28_20
    | 21, _ => b28_21
    | 22, _ => b28_22
    | 23, _ => b28_23
    | 24, _ => b28_24
    | 25, _ => b28_25
    | 26, _ => b28_26
    | n + 27, h => absurd h (by omega)

end Field8904
