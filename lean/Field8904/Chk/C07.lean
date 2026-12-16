import Field8904.Cert

/-! Block 7 of 81: entries `243·7` to `243·7 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b07_00 : (List.range' (243 * 7 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b07_01 : (List.range' (243 * 7 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b07_02 : (List.range' (243 * 7 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b07_03 : (List.range' (243 * 7 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b07_04 : (List.range' (243 * 7 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b07_05 : (List.range' (243 * 7 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b07_06 : (List.range' (243 * 7 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b07_07 : (List.range' (243 * 7 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b07_08 : (List.range' (243 * 7 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b07_09 : (List.range' (243 * 7 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b07_10 : (List.range' (243 * 7 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b07_11 : (List.range' (243 * 7 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b07_12 : (List.range' (243 * 7 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b07_13 : (List.range' (243 * 7 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b07_14 : (List.range' (243 * 7 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b07_15 : (List.range' (243 * 7 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b07_16 : (List.range' (243 * 7 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b07_17 : (List.range' (243 * 7 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b07_18 : (List.range' (243 * 7 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b07_19 : (List.range' (243 * 7 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b07_20 : (List.range' (243 * 7 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b07_21 : (List.range' (243 * 7 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b07_22 : (List.range' (243 * 7 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b07_23 : (List.range' (243 * 7 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b07_24 : (List.range' (243 * 7 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b07_25 : (List.range' (243 * 7 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b07_26 : (List.range' (243 * 7 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk07 : (List.range' (243 * 7) 243).all fB = true :=
  all_blocks (243 * 7) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b07_00
    | 1, _ => b07_01
    | 2, _ => b07_02
    | 3, _ => b07_03
    | 4, _ => b07_04
    | 5, _ => b07_05
    | 6, _ => b07_06
    | 7, _ => b07_07
    | 8, _ => b07_08
    | 9, _ => b07_09
    | 10, _ => b07_10
    | 11, _ => b07_11
    | 12, _ => b07_12
    | 13, _ => b07_13
    | 14, _ => b07_14
    | 15, _ => b07_15
    | 16, _ => b07_16
    | 17, _ => b07_17
    | 18, _ => b07_18
    | 19, _ => b07_19
    | 20, _ => b07_20
    | 21, _ => b07_21
    | 22, _ => b07_22
    | 23, _ => b07_23
    | 24, _ => b07_24
    | 25, _ => b07_25
    | 26, _ => b07_26
    | n + 27, h => absurd h (by omega)

end Field8904
