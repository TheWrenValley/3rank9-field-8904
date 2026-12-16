import Field8904.Cert

/-! Block 2 of 81: entries `243·2` to `243·2 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b02_00 : (List.range' (243 * 2 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b02_01 : (List.range' (243 * 2 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b02_02 : (List.range' (243 * 2 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b02_03 : (List.range' (243 * 2 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b02_04 : (List.range' (243 * 2 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b02_05 : (List.range' (243 * 2 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b02_06 : (List.range' (243 * 2 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b02_07 : (List.range' (243 * 2 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b02_08 : (List.range' (243 * 2 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b02_09 : (List.range' (243 * 2 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b02_10 : (List.range' (243 * 2 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b02_11 : (List.range' (243 * 2 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b02_12 : (List.range' (243 * 2 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b02_13 : (List.range' (243 * 2 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b02_14 : (List.range' (243 * 2 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b02_15 : (List.range' (243 * 2 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b02_16 : (List.range' (243 * 2 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b02_17 : (List.range' (243 * 2 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b02_18 : (List.range' (243 * 2 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b02_19 : (List.range' (243 * 2 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b02_20 : (List.range' (243 * 2 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b02_21 : (List.range' (243 * 2 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b02_22 : (List.range' (243 * 2 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b02_23 : (List.range' (243 * 2 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b02_24 : (List.range' (243 * 2 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b02_25 : (List.range' (243 * 2 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b02_26 : (List.range' (243 * 2 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk02 : (List.range' (243 * 2) 243).all fB = true :=
  all_blocks (243 * 2) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b02_00
    | 1, _ => b02_01
    | 2, _ => b02_02
    | 3, _ => b02_03
    | 4, _ => b02_04
    | 5, _ => b02_05
    | 6, _ => b02_06
    | 7, _ => b02_07
    | 8, _ => b02_08
    | 9, _ => b02_09
    | 10, _ => b02_10
    | 11, _ => b02_11
    | 12, _ => b02_12
    | 13, _ => b02_13
    | 14, _ => b02_14
    | 15, _ => b02_15
    | 16, _ => b02_16
    | 17, _ => b02_17
    | 18, _ => b02_18
    | 19, _ => b02_19
    | 20, _ => b02_20
    | 21, _ => b02_21
    | 22, _ => b02_22
    | 23, _ => b02_23
    | 24, _ => b02_24
    | 25, _ => b02_25
    | 26, _ => b02_26
    | n + 27, h => absurd h (by omega)

end Field8904
