import Field8904.Cert

/-! Block 31 of 81: entries `243·31` to `243·31 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b31_00 : (List.range' (243 * 31 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b31_01 : (List.range' (243 * 31 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b31_02 : (List.range' (243 * 31 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b31_03 : (List.range' (243 * 31 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b31_04 : (List.range' (243 * 31 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b31_05 : (List.range' (243 * 31 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b31_06 : (List.range' (243 * 31 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b31_07 : (List.range' (243 * 31 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b31_08 : (List.range' (243 * 31 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b31_09 : (List.range' (243 * 31 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b31_10 : (List.range' (243 * 31 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b31_11 : (List.range' (243 * 31 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b31_12 : (List.range' (243 * 31 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b31_13 : (List.range' (243 * 31 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b31_14 : (List.range' (243 * 31 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b31_15 : (List.range' (243 * 31 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b31_16 : (List.range' (243 * 31 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b31_17 : (List.range' (243 * 31 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b31_18 : (List.range' (243 * 31 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b31_19 : (List.range' (243 * 31 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b31_20 : (List.range' (243 * 31 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b31_21 : (List.range' (243 * 31 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b31_22 : (List.range' (243 * 31 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b31_23 : (List.range' (243 * 31 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b31_24 : (List.range' (243 * 31 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b31_25 : (List.range' (243 * 31 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b31_26 : (List.range' (243 * 31 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk31 : (List.range' (243 * 31) 243).all fB = true :=
  all_blocks (243 * 31) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b31_00
    | 1, _ => b31_01
    | 2, _ => b31_02
    | 3, _ => b31_03
    | 4, _ => b31_04
    | 5, _ => b31_05
    | 6, _ => b31_06
    | 7, _ => b31_07
    | 8, _ => b31_08
    | 9, _ => b31_09
    | 10, _ => b31_10
    | 11, _ => b31_11
    | 12, _ => b31_12
    | 13, _ => b31_13
    | 14, _ => b31_14
    | 15, _ => b31_15
    | 16, _ => b31_16
    | 17, _ => b31_17
    | 18, _ => b31_18
    | 19, _ => b31_19
    | 20, _ => b31_20
    | 21, _ => b31_21
    | 22, _ => b31_22
    | 23, _ => b31_23
    | 24, _ => b31_24
    | 25, _ => b31_25
    | 26, _ => b31_26
    | n + 27, h => absurd h (by omega)

end Field8904
