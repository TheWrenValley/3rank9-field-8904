import Field8904.Cert

/-! Block 10 of 81: entries `243·10` to `243·10 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b10_00 : (List.range' (243 * 10 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b10_01 : (List.range' (243 * 10 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b10_02 : (List.range' (243 * 10 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b10_03 : (List.range' (243 * 10 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b10_04 : (List.range' (243 * 10 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b10_05 : (List.range' (243 * 10 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b10_06 : (List.range' (243 * 10 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b10_07 : (List.range' (243 * 10 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b10_08 : (List.range' (243 * 10 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b10_09 : (List.range' (243 * 10 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b10_10 : (List.range' (243 * 10 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b10_11 : (List.range' (243 * 10 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b10_12 : (List.range' (243 * 10 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b10_13 : (List.range' (243 * 10 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b10_14 : (List.range' (243 * 10 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b10_15 : (List.range' (243 * 10 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b10_16 : (List.range' (243 * 10 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b10_17 : (List.range' (243 * 10 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b10_18 : (List.range' (243 * 10 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b10_19 : (List.range' (243 * 10 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b10_20 : (List.range' (243 * 10 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b10_21 : (List.range' (243 * 10 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b10_22 : (List.range' (243 * 10 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b10_23 : (List.range' (243 * 10 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b10_24 : (List.range' (243 * 10 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b10_25 : (List.range' (243 * 10 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b10_26 : (List.range' (243 * 10 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk10 : (List.range' (243 * 10) 243).all fB = true :=
  all_blocks (243 * 10) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b10_00
    | 1, _ => b10_01
    | 2, _ => b10_02
    | 3, _ => b10_03
    | 4, _ => b10_04
    | 5, _ => b10_05
    | 6, _ => b10_06
    | 7, _ => b10_07
    | 8, _ => b10_08
    | 9, _ => b10_09
    | 10, _ => b10_10
    | 11, _ => b10_11
    | 12, _ => b10_12
    | 13, _ => b10_13
    | 14, _ => b10_14
    | 15, _ => b10_15
    | 16, _ => b10_16
    | 17, _ => b10_17
    | 18, _ => b10_18
    | 19, _ => b10_19
    | 20, _ => b10_20
    | 21, _ => b10_21
    | 22, _ => b10_22
    | 23, _ => b10_23
    | 24, _ => b10_24
    | 25, _ => b10_25
    | 26, _ => b10_26
    | n + 27, h => absurd h (by omega)

end Field8904
