import Field8904.Cert

/-! Block 36 of 81: entries `243·36` to `243·36 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b36_00 : (List.range' (243 * 36 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b36_01 : (List.range' (243 * 36 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b36_02 : (List.range' (243 * 36 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b36_03 : (List.range' (243 * 36 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b36_04 : (List.range' (243 * 36 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b36_05 : (List.range' (243 * 36 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b36_06 : (List.range' (243 * 36 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b36_07 : (List.range' (243 * 36 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b36_08 : (List.range' (243 * 36 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b36_09 : (List.range' (243 * 36 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b36_10 : (List.range' (243 * 36 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b36_11 : (List.range' (243 * 36 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b36_12 : (List.range' (243 * 36 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b36_13 : (List.range' (243 * 36 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b36_14 : (List.range' (243 * 36 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b36_15 : (List.range' (243 * 36 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b36_16 : (List.range' (243 * 36 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b36_17 : (List.range' (243 * 36 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b36_18 : (List.range' (243 * 36 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b36_19 : (List.range' (243 * 36 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b36_20 : (List.range' (243 * 36 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b36_21 : (List.range' (243 * 36 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b36_22 : (List.range' (243 * 36 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b36_23 : (List.range' (243 * 36 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b36_24 : (List.range' (243 * 36 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b36_25 : (List.range' (243 * 36 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b36_26 : (List.range' (243 * 36 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk36 : (List.range' (243 * 36) 243).all fB = true :=
  all_blocks (243 * 36) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b36_00
    | 1, _ => b36_01
    | 2, _ => b36_02
    | 3, _ => b36_03
    | 4, _ => b36_04
    | 5, _ => b36_05
    | 6, _ => b36_06
    | 7, _ => b36_07
    | 8, _ => b36_08
    | 9, _ => b36_09
    | 10, _ => b36_10
    | 11, _ => b36_11
    | 12, _ => b36_12
    | 13, _ => b36_13
    | 14, _ => b36_14
    | 15, _ => b36_15
    | 16, _ => b36_16
    | 17, _ => b36_17
    | 18, _ => b36_18
    | 19, _ => b36_19
    | 20, _ => b36_20
    | 21, _ => b36_21
    | 22, _ => b36_22
    | 23, _ => b36_23
    | 24, _ => b36_24
    | 25, _ => b36_25
    | 26, _ => b36_26
    | n + 27, h => absurd h (by omega)

end Field8904
