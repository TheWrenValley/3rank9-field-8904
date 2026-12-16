import Field8904.Cert

/-! Block 13 of 81: entries `243·13` to `243·13 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b13_00 : (List.range' (243 * 13 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b13_01 : (List.range' (243 * 13 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b13_02 : (List.range' (243 * 13 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b13_03 : (List.range' (243 * 13 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b13_04 : (List.range' (243 * 13 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b13_05 : (List.range' (243 * 13 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b13_06 : (List.range' (243 * 13 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b13_07 : (List.range' (243 * 13 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b13_08 : (List.range' (243 * 13 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b13_09 : (List.range' (243 * 13 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b13_10 : (List.range' (243 * 13 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b13_11 : (List.range' (243 * 13 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b13_12 : (List.range' (243 * 13 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b13_13 : (List.range' (243 * 13 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b13_14 : (List.range' (243 * 13 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b13_15 : (List.range' (243 * 13 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b13_16 : (List.range' (243 * 13 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b13_17 : (List.range' (243 * 13 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b13_18 : (List.range' (243 * 13 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b13_19 : (List.range' (243 * 13 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b13_20 : (List.range' (243 * 13 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b13_21 : (List.range' (243 * 13 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b13_22 : (List.range' (243 * 13 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b13_23 : (List.range' (243 * 13 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b13_24 : (List.range' (243 * 13 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b13_25 : (List.range' (243 * 13 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b13_26 : (List.range' (243 * 13 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk13 : (List.range' (243 * 13) 243).all fB = true :=
  all_blocks (243 * 13) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b13_00
    | 1, _ => b13_01
    | 2, _ => b13_02
    | 3, _ => b13_03
    | 4, _ => b13_04
    | 5, _ => b13_05
    | 6, _ => b13_06
    | 7, _ => b13_07
    | 8, _ => b13_08
    | 9, _ => b13_09
    | 10, _ => b13_10
    | 11, _ => b13_11
    | 12, _ => b13_12
    | 13, _ => b13_13
    | 14, _ => b13_14
    | 15, _ => b13_15
    | 16, _ => b13_16
    | 17, _ => b13_17
    | 18, _ => b13_18
    | 19, _ => b13_19
    | 20, _ => b13_20
    | 21, _ => b13_21
    | 22, _ => b13_22
    | 23, _ => b13_23
    | 24, _ => b13_24
    | 25, _ => b13_25
    | 26, _ => b13_26
    | n + 27, h => absurd h (by omega)

end Field8904
