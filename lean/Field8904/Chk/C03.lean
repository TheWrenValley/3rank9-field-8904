import Field8904.Cert

/-! Block 3 of 81: entries `243·3` to `243·3 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b03_00 : (List.range' (243 * 3 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b03_01 : (List.range' (243 * 3 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b03_02 : (List.range' (243 * 3 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b03_03 : (List.range' (243 * 3 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b03_04 : (List.range' (243 * 3 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b03_05 : (List.range' (243 * 3 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b03_06 : (List.range' (243 * 3 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b03_07 : (List.range' (243 * 3 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b03_08 : (List.range' (243 * 3 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b03_09 : (List.range' (243 * 3 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b03_10 : (List.range' (243 * 3 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b03_11 : (List.range' (243 * 3 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b03_12 : (List.range' (243 * 3 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b03_13 : (List.range' (243 * 3 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b03_14 : (List.range' (243 * 3 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b03_15 : (List.range' (243 * 3 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b03_16 : (List.range' (243 * 3 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b03_17 : (List.range' (243 * 3 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b03_18 : (List.range' (243 * 3 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b03_19 : (List.range' (243 * 3 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b03_20 : (List.range' (243 * 3 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b03_21 : (List.range' (243 * 3 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b03_22 : (List.range' (243 * 3 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b03_23 : (List.range' (243 * 3 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b03_24 : (List.range' (243 * 3 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b03_25 : (List.range' (243 * 3 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b03_26 : (List.range' (243 * 3 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk03 : (List.range' (243 * 3) 243).all fB = true :=
  all_blocks (243 * 3) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b03_00
    | 1, _ => b03_01
    | 2, _ => b03_02
    | 3, _ => b03_03
    | 4, _ => b03_04
    | 5, _ => b03_05
    | 6, _ => b03_06
    | 7, _ => b03_07
    | 8, _ => b03_08
    | 9, _ => b03_09
    | 10, _ => b03_10
    | 11, _ => b03_11
    | 12, _ => b03_12
    | 13, _ => b03_13
    | 14, _ => b03_14
    | 15, _ => b03_15
    | 16, _ => b03_16
    | 17, _ => b03_17
    | 18, _ => b03_18
    | 19, _ => b03_19
    | 20, _ => b03_20
    | 21, _ => b03_21
    | 22, _ => b03_22
    | 23, _ => b03_23
    | 24, _ => b03_24
    | 25, _ => b03_25
    | 26, _ => b03_26
    | n + 27, h => absurd h (by omega)

end Field8904
