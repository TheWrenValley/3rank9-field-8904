import Field8904.Cert

/-! Block 75 of 81: entries `243·75` to `243·75 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b75_00 : (List.range' (243 * 75 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b75_01 : (List.range' (243 * 75 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b75_02 : (List.range' (243 * 75 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b75_03 : (List.range' (243 * 75 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b75_04 : (List.range' (243 * 75 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b75_05 : (List.range' (243 * 75 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b75_06 : (List.range' (243 * 75 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b75_07 : (List.range' (243 * 75 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b75_08 : (List.range' (243 * 75 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b75_09 : (List.range' (243 * 75 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b75_10 : (List.range' (243 * 75 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b75_11 : (List.range' (243 * 75 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b75_12 : (List.range' (243 * 75 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b75_13 : (List.range' (243 * 75 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b75_14 : (List.range' (243 * 75 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b75_15 : (List.range' (243 * 75 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b75_16 : (List.range' (243 * 75 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b75_17 : (List.range' (243 * 75 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b75_18 : (List.range' (243 * 75 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b75_19 : (List.range' (243 * 75 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b75_20 : (List.range' (243 * 75 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b75_21 : (List.range' (243 * 75 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b75_22 : (List.range' (243 * 75 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b75_23 : (List.range' (243 * 75 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b75_24 : (List.range' (243 * 75 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b75_25 : (List.range' (243 * 75 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b75_26 : (List.range' (243 * 75 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk75 : (List.range' (243 * 75) 243).all fB = true :=
  all_blocks (243 * 75) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b75_00
    | 1, _ => b75_01
    | 2, _ => b75_02
    | 3, _ => b75_03
    | 4, _ => b75_04
    | 5, _ => b75_05
    | 6, _ => b75_06
    | 7, _ => b75_07
    | 8, _ => b75_08
    | 9, _ => b75_09
    | 10, _ => b75_10
    | 11, _ => b75_11
    | 12, _ => b75_12
    | 13, _ => b75_13
    | 14, _ => b75_14
    | 15, _ => b75_15
    | 16, _ => b75_16
    | 17, _ => b75_17
    | 18, _ => b75_18
    | 19, _ => b75_19
    | 20, _ => b75_20
    | 21, _ => b75_21
    | 22, _ => b75_22
    | 23, _ => b75_23
    | 24, _ => b75_24
    | 25, _ => b75_25
    | 26, _ => b75_26
    | n + 27, h => absurd h (by omega)

end Field8904
