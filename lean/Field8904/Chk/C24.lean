import Field8904.Cert

/-! Block 24 of 81: entries `243·24` to `243·24 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b24_00 : (List.range' (243 * 24 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b24_01 : (List.range' (243 * 24 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b24_02 : (List.range' (243 * 24 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b24_03 : (List.range' (243 * 24 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b24_04 : (List.range' (243 * 24 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b24_05 : (List.range' (243 * 24 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b24_06 : (List.range' (243 * 24 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b24_07 : (List.range' (243 * 24 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b24_08 : (List.range' (243 * 24 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b24_09 : (List.range' (243 * 24 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b24_10 : (List.range' (243 * 24 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b24_11 : (List.range' (243 * 24 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b24_12 : (List.range' (243 * 24 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b24_13 : (List.range' (243 * 24 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b24_14 : (List.range' (243 * 24 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b24_15 : (List.range' (243 * 24 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b24_16 : (List.range' (243 * 24 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b24_17 : (List.range' (243 * 24 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b24_18 : (List.range' (243 * 24 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b24_19 : (List.range' (243 * 24 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b24_20 : (List.range' (243 * 24 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b24_21 : (List.range' (243 * 24 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b24_22 : (List.range' (243 * 24 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b24_23 : (List.range' (243 * 24 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b24_24 : (List.range' (243 * 24 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b24_25 : (List.range' (243 * 24 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b24_26 : (List.range' (243 * 24 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk24 : (List.range' (243 * 24) 243).all fB = true :=
  all_blocks (243 * 24) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b24_00
    | 1, _ => b24_01
    | 2, _ => b24_02
    | 3, _ => b24_03
    | 4, _ => b24_04
    | 5, _ => b24_05
    | 6, _ => b24_06
    | 7, _ => b24_07
    | 8, _ => b24_08
    | 9, _ => b24_09
    | 10, _ => b24_10
    | 11, _ => b24_11
    | 12, _ => b24_12
    | 13, _ => b24_13
    | 14, _ => b24_14
    | 15, _ => b24_15
    | 16, _ => b24_16
    | 17, _ => b24_17
    | 18, _ => b24_18
    | 19, _ => b24_19
    | 20, _ => b24_20
    | 21, _ => b24_21
    | 22, _ => b24_22
    | 23, _ => b24_23
    | 24, _ => b24_24
    | 25, _ => b24_25
    | 26, _ => b24_26
    | n + 27, h => absurd h (by omega)

end Field8904
