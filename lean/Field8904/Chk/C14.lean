import Field8904.Cert

/-! Block 14 of 81: entries `243·14` to `243·14 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b14_00 : (List.range' (243 * 14 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b14_01 : (List.range' (243 * 14 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b14_02 : (List.range' (243 * 14 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b14_03 : (List.range' (243 * 14 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b14_04 : (List.range' (243 * 14 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b14_05 : (List.range' (243 * 14 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b14_06 : (List.range' (243 * 14 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b14_07 : (List.range' (243 * 14 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b14_08 : (List.range' (243 * 14 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b14_09 : (List.range' (243 * 14 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b14_10 : (List.range' (243 * 14 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b14_11 : (List.range' (243 * 14 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b14_12 : (List.range' (243 * 14 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b14_13 : (List.range' (243 * 14 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b14_14 : (List.range' (243 * 14 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b14_15 : (List.range' (243 * 14 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b14_16 : (List.range' (243 * 14 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b14_17 : (List.range' (243 * 14 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b14_18 : (List.range' (243 * 14 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b14_19 : (List.range' (243 * 14 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b14_20 : (List.range' (243 * 14 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b14_21 : (List.range' (243 * 14 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b14_22 : (List.range' (243 * 14 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b14_23 : (List.range' (243 * 14 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b14_24 : (List.range' (243 * 14 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b14_25 : (List.range' (243 * 14 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b14_26 : (List.range' (243 * 14 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk14 : (List.range' (243 * 14) 243).all fB = true :=
  all_blocks (243 * 14) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b14_00
    | 1, _ => b14_01
    | 2, _ => b14_02
    | 3, _ => b14_03
    | 4, _ => b14_04
    | 5, _ => b14_05
    | 6, _ => b14_06
    | 7, _ => b14_07
    | 8, _ => b14_08
    | 9, _ => b14_09
    | 10, _ => b14_10
    | 11, _ => b14_11
    | 12, _ => b14_12
    | 13, _ => b14_13
    | 14, _ => b14_14
    | 15, _ => b14_15
    | 16, _ => b14_16
    | 17, _ => b14_17
    | 18, _ => b14_18
    | 19, _ => b14_19
    | 20, _ => b14_20
    | 21, _ => b14_21
    | 22, _ => b14_22
    | 23, _ => b14_23
    | 24, _ => b14_24
    | 25, _ => b14_25
    | 26, _ => b14_26
    | n + 27, h => absurd h (by omega)

end Field8904
