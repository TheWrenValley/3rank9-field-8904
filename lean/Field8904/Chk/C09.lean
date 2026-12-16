import Field8904.Cert

/-! Block 9 of 81: entries `243·9` to `243·9 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b09_00 : (List.range' (243 * 9 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b09_01 : (List.range' (243 * 9 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b09_02 : (List.range' (243 * 9 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b09_03 : (List.range' (243 * 9 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b09_04 : (List.range' (243 * 9 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b09_05 : (List.range' (243 * 9 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b09_06 : (List.range' (243 * 9 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b09_07 : (List.range' (243 * 9 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b09_08 : (List.range' (243 * 9 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b09_09 : (List.range' (243 * 9 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b09_10 : (List.range' (243 * 9 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b09_11 : (List.range' (243 * 9 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b09_12 : (List.range' (243 * 9 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b09_13 : (List.range' (243 * 9 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b09_14 : (List.range' (243 * 9 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b09_15 : (List.range' (243 * 9 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b09_16 : (List.range' (243 * 9 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b09_17 : (List.range' (243 * 9 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b09_18 : (List.range' (243 * 9 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b09_19 : (List.range' (243 * 9 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b09_20 : (List.range' (243 * 9 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b09_21 : (List.range' (243 * 9 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b09_22 : (List.range' (243 * 9 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b09_23 : (List.range' (243 * 9 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b09_24 : (List.range' (243 * 9 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b09_25 : (List.range' (243 * 9 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b09_26 : (List.range' (243 * 9 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk09 : (List.range' (243 * 9) 243).all fB = true :=
  all_blocks (243 * 9) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b09_00
    | 1, _ => b09_01
    | 2, _ => b09_02
    | 3, _ => b09_03
    | 4, _ => b09_04
    | 5, _ => b09_05
    | 6, _ => b09_06
    | 7, _ => b09_07
    | 8, _ => b09_08
    | 9, _ => b09_09
    | 10, _ => b09_10
    | 11, _ => b09_11
    | 12, _ => b09_12
    | 13, _ => b09_13
    | 14, _ => b09_14
    | 15, _ => b09_15
    | 16, _ => b09_16
    | 17, _ => b09_17
    | 18, _ => b09_18
    | 19, _ => b09_19
    | 20, _ => b09_20
    | 21, _ => b09_21
    | 22, _ => b09_22
    | 23, _ => b09_23
    | 24, _ => b09_24
    | 25, _ => b09_25
    | 26, _ => b09_26
    | n + 27, h => absurd h (by omega)

end Field8904
