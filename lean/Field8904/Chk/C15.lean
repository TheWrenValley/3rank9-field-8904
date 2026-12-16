import Field8904.Cert

/-! Block 15 of 81: entries `243·15` to `243·15 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b15_00 : (List.range' (243 * 15 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b15_01 : (List.range' (243 * 15 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b15_02 : (List.range' (243 * 15 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b15_03 : (List.range' (243 * 15 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b15_04 : (List.range' (243 * 15 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b15_05 : (List.range' (243 * 15 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b15_06 : (List.range' (243 * 15 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b15_07 : (List.range' (243 * 15 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b15_08 : (List.range' (243 * 15 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b15_09 : (List.range' (243 * 15 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b15_10 : (List.range' (243 * 15 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b15_11 : (List.range' (243 * 15 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b15_12 : (List.range' (243 * 15 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b15_13 : (List.range' (243 * 15 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b15_14 : (List.range' (243 * 15 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b15_15 : (List.range' (243 * 15 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b15_16 : (List.range' (243 * 15 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b15_17 : (List.range' (243 * 15 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b15_18 : (List.range' (243 * 15 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b15_19 : (List.range' (243 * 15 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b15_20 : (List.range' (243 * 15 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b15_21 : (List.range' (243 * 15 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b15_22 : (List.range' (243 * 15 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b15_23 : (List.range' (243 * 15 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b15_24 : (List.range' (243 * 15 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b15_25 : (List.range' (243 * 15 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b15_26 : (List.range' (243 * 15 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk15 : (List.range' (243 * 15) 243).all fB = true :=
  all_blocks (243 * 15) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b15_00
    | 1, _ => b15_01
    | 2, _ => b15_02
    | 3, _ => b15_03
    | 4, _ => b15_04
    | 5, _ => b15_05
    | 6, _ => b15_06
    | 7, _ => b15_07
    | 8, _ => b15_08
    | 9, _ => b15_09
    | 10, _ => b15_10
    | 11, _ => b15_11
    | 12, _ => b15_12
    | 13, _ => b15_13
    | 14, _ => b15_14
    | 15, _ => b15_15
    | 16, _ => b15_16
    | 17, _ => b15_17
    | 18, _ => b15_18
    | 19, _ => b15_19
    | 20, _ => b15_20
    | 21, _ => b15_21
    | 22, _ => b15_22
    | 23, _ => b15_23
    | 24, _ => b15_24
    | 25, _ => b15_25
    | 26, _ => b15_26
    | n + 27, h => absurd h (by omega)

end Field8904
