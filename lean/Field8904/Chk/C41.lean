import Field8904.Cert

/-! Block 41 of 81: entries `243·41` to `243·41 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b41_00 : (List.range' (243 * 41 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b41_01 : (List.range' (243 * 41 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b41_02 : (List.range' (243 * 41 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b41_03 : (List.range' (243 * 41 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b41_04 : (List.range' (243 * 41 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b41_05 : (List.range' (243 * 41 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b41_06 : (List.range' (243 * 41 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b41_07 : (List.range' (243 * 41 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b41_08 : (List.range' (243 * 41 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b41_09 : (List.range' (243 * 41 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b41_10 : (List.range' (243 * 41 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b41_11 : (List.range' (243 * 41 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b41_12 : (List.range' (243 * 41 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b41_13 : (List.range' (243 * 41 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b41_14 : (List.range' (243 * 41 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b41_15 : (List.range' (243 * 41 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b41_16 : (List.range' (243 * 41 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b41_17 : (List.range' (243 * 41 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b41_18 : (List.range' (243 * 41 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b41_19 : (List.range' (243 * 41 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b41_20 : (List.range' (243 * 41 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b41_21 : (List.range' (243 * 41 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b41_22 : (List.range' (243 * 41 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b41_23 : (List.range' (243 * 41 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b41_24 : (List.range' (243 * 41 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b41_25 : (List.range' (243 * 41 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b41_26 : (List.range' (243 * 41 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk41 : (List.range' (243 * 41) 243).all fB = true :=
  all_blocks (243 * 41) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b41_00
    | 1, _ => b41_01
    | 2, _ => b41_02
    | 3, _ => b41_03
    | 4, _ => b41_04
    | 5, _ => b41_05
    | 6, _ => b41_06
    | 7, _ => b41_07
    | 8, _ => b41_08
    | 9, _ => b41_09
    | 10, _ => b41_10
    | 11, _ => b41_11
    | 12, _ => b41_12
    | 13, _ => b41_13
    | 14, _ => b41_14
    | 15, _ => b41_15
    | 16, _ => b41_16
    | 17, _ => b41_17
    | 18, _ => b41_18
    | 19, _ => b41_19
    | 20, _ => b41_20
    | 21, _ => b41_21
    | 22, _ => b41_22
    | 23, _ => b41_23
    | 24, _ => b41_24
    | 25, _ => b41_25
    | 26, _ => b41_26
    | n + 27, h => absurd h (by omega)

end Field8904
