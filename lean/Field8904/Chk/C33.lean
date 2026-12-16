import Field8904.Cert

/-! Block 33 of 81: entries `243·33` to `243·33 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b33_00 : (List.range' (243 * 33 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b33_01 : (List.range' (243 * 33 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b33_02 : (List.range' (243 * 33 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b33_03 : (List.range' (243 * 33 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b33_04 : (List.range' (243 * 33 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b33_05 : (List.range' (243 * 33 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b33_06 : (List.range' (243 * 33 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b33_07 : (List.range' (243 * 33 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b33_08 : (List.range' (243 * 33 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b33_09 : (List.range' (243 * 33 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b33_10 : (List.range' (243 * 33 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b33_11 : (List.range' (243 * 33 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b33_12 : (List.range' (243 * 33 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b33_13 : (List.range' (243 * 33 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b33_14 : (List.range' (243 * 33 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b33_15 : (List.range' (243 * 33 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b33_16 : (List.range' (243 * 33 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b33_17 : (List.range' (243 * 33 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b33_18 : (List.range' (243 * 33 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b33_19 : (List.range' (243 * 33 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b33_20 : (List.range' (243 * 33 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b33_21 : (List.range' (243 * 33 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b33_22 : (List.range' (243 * 33 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b33_23 : (List.range' (243 * 33 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b33_24 : (List.range' (243 * 33 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b33_25 : (List.range' (243 * 33 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b33_26 : (List.range' (243 * 33 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk33 : (List.range' (243 * 33) 243).all fB = true :=
  all_blocks (243 * 33) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b33_00
    | 1, _ => b33_01
    | 2, _ => b33_02
    | 3, _ => b33_03
    | 4, _ => b33_04
    | 5, _ => b33_05
    | 6, _ => b33_06
    | 7, _ => b33_07
    | 8, _ => b33_08
    | 9, _ => b33_09
    | 10, _ => b33_10
    | 11, _ => b33_11
    | 12, _ => b33_12
    | 13, _ => b33_13
    | 14, _ => b33_14
    | 15, _ => b33_15
    | 16, _ => b33_16
    | 17, _ => b33_17
    | 18, _ => b33_18
    | 19, _ => b33_19
    | 20, _ => b33_20
    | 21, _ => b33_21
    | 22, _ => b33_22
    | 23, _ => b33_23
    | 24, _ => b33_24
    | 25, _ => b33_25
    | 26, _ => b33_26
    | n + 27, h => absurd h (by omega)

end Field8904
