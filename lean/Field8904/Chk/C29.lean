import Field8904.Cert

/-! Block 29 of 81: entries `243·29` to `243·29 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b29_00 : (List.range' (243 * 29 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b29_01 : (List.range' (243 * 29 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b29_02 : (List.range' (243 * 29 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b29_03 : (List.range' (243 * 29 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b29_04 : (List.range' (243 * 29 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b29_05 : (List.range' (243 * 29 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b29_06 : (List.range' (243 * 29 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b29_07 : (List.range' (243 * 29 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b29_08 : (List.range' (243 * 29 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b29_09 : (List.range' (243 * 29 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b29_10 : (List.range' (243 * 29 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b29_11 : (List.range' (243 * 29 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b29_12 : (List.range' (243 * 29 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b29_13 : (List.range' (243 * 29 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b29_14 : (List.range' (243 * 29 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b29_15 : (List.range' (243 * 29 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b29_16 : (List.range' (243 * 29 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b29_17 : (List.range' (243 * 29 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b29_18 : (List.range' (243 * 29 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b29_19 : (List.range' (243 * 29 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b29_20 : (List.range' (243 * 29 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b29_21 : (List.range' (243 * 29 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b29_22 : (List.range' (243 * 29 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b29_23 : (List.range' (243 * 29 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b29_24 : (List.range' (243 * 29 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b29_25 : (List.range' (243 * 29 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b29_26 : (List.range' (243 * 29 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk29 : (List.range' (243 * 29) 243).all fB = true :=
  all_blocks (243 * 29) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b29_00
    | 1, _ => b29_01
    | 2, _ => b29_02
    | 3, _ => b29_03
    | 4, _ => b29_04
    | 5, _ => b29_05
    | 6, _ => b29_06
    | 7, _ => b29_07
    | 8, _ => b29_08
    | 9, _ => b29_09
    | 10, _ => b29_10
    | 11, _ => b29_11
    | 12, _ => b29_12
    | 13, _ => b29_13
    | 14, _ => b29_14
    | 15, _ => b29_15
    | 16, _ => b29_16
    | 17, _ => b29_17
    | 18, _ => b29_18
    | 19, _ => b29_19
    | 20, _ => b29_20
    | 21, _ => b29_21
    | 22, _ => b29_22
    | 23, _ => b29_23
    | 24, _ => b29_24
    | 25, _ => b29_25
    | 26, _ => b29_26
    | n + 27, h => absurd h (by omega)

end Field8904
