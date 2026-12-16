import Field8904.Cert

/-! Block 59 of 81: entries `243·59` to `243·59 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b59_00 : (List.range' (243 * 59 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b59_01 : (List.range' (243 * 59 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b59_02 : (List.range' (243 * 59 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b59_03 : (List.range' (243 * 59 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b59_04 : (List.range' (243 * 59 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b59_05 : (List.range' (243 * 59 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b59_06 : (List.range' (243 * 59 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b59_07 : (List.range' (243 * 59 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b59_08 : (List.range' (243 * 59 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b59_09 : (List.range' (243 * 59 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b59_10 : (List.range' (243 * 59 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b59_11 : (List.range' (243 * 59 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b59_12 : (List.range' (243 * 59 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b59_13 : (List.range' (243 * 59 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b59_14 : (List.range' (243 * 59 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b59_15 : (List.range' (243 * 59 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b59_16 : (List.range' (243 * 59 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b59_17 : (List.range' (243 * 59 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b59_18 : (List.range' (243 * 59 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b59_19 : (List.range' (243 * 59 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b59_20 : (List.range' (243 * 59 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b59_21 : (List.range' (243 * 59 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b59_22 : (List.range' (243 * 59 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b59_23 : (List.range' (243 * 59 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b59_24 : (List.range' (243 * 59 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b59_25 : (List.range' (243 * 59 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b59_26 : (List.range' (243 * 59 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk59 : (List.range' (243 * 59) 243).all fB = true :=
  all_blocks (243 * 59) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b59_00
    | 1, _ => b59_01
    | 2, _ => b59_02
    | 3, _ => b59_03
    | 4, _ => b59_04
    | 5, _ => b59_05
    | 6, _ => b59_06
    | 7, _ => b59_07
    | 8, _ => b59_08
    | 9, _ => b59_09
    | 10, _ => b59_10
    | 11, _ => b59_11
    | 12, _ => b59_12
    | 13, _ => b59_13
    | 14, _ => b59_14
    | 15, _ => b59_15
    | 16, _ => b59_16
    | 17, _ => b59_17
    | 18, _ => b59_18
    | 19, _ => b59_19
    | 20, _ => b59_20
    | 21, _ => b59_21
    | 22, _ => b59_22
    | 23, _ => b59_23
    | 24, _ => b59_24
    | 25, _ => b59_25
    | 26, _ => b59_26
    | n + 27, h => absurd h (by omega)

end Field8904
