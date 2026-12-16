import Field8904.Cert

/-! Block 25 of 81: entries `243·25` to `243·25 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b25_00 : (List.range' (243 * 25 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b25_01 : (List.range' (243 * 25 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b25_02 : (List.range' (243 * 25 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b25_03 : (List.range' (243 * 25 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b25_04 : (List.range' (243 * 25 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b25_05 : (List.range' (243 * 25 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b25_06 : (List.range' (243 * 25 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b25_07 : (List.range' (243 * 25 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b25_08 : (List.range' (243 * 25 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b25_09 : (List.range' (243 * 25 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b25_10 : (List.range' (243 * 25 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b25_11 : (List.range' (243 * 25 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b25_12 : (List.range' (243 * 25 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b25_13 : (List.range' (243 * 25 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b25_14 : (List.range' (243 * 25 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b25_15 : (List.range' (243 * 25 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b25_16 : (List.range' (243 * 25 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b25_17 : (List.range' (243 * 25 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b25_18 : (List.range' (243 * 25 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b25_19 : (List.range' (243 * 25 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b25_20 : (List.range' (243 * 25 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b25_21 : (List.range' (243 * 25 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b25_22 : (List.range' (243 * 25 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b25_23 : (List.range' (243 * 25 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b25_24 : (List.range' (243 * 25 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b25_25 : (List.range' (243 * 25 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b25_26 : (List.range' (243 * 25 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk25 : (List.range' (243 * 25) 243).all fB = true :=
  all_blocks (243 * 25) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b25_00
    | 1, _ => b25_01
    | 2, _ => b25_02
    | 3, _ => b25_03
    | 4, _ => b25_04
    | 5, _ => b25_05
    | 6, _ => b25_06
    | 7, _ => b25_07
    | 8, _ => b25_08
    | 9, _ => b25_09
    | 10, _ => b25_10
    | 11, _ => b25_11
    | 12, _ => b25_12
    | 13, _ => b25_13
    | 14, _ => b25_14
    | 15, _ => b25_15
    | 16, _ => b25_16
    | 17, _ => b25_17
    | 18, _ => b25_18
    | 19, _ => b25_19
    | 20, _ => b25_20
    | 21, _ => b25_21
    | 22, _ => b25_22
    | 23, _ => b25_23
    | 24, _ => b25_24
    | 25, _ => b25_25
    | 26, _ => b25_26
    | n + 27, h => absurd h (by omega)

end Field8904
