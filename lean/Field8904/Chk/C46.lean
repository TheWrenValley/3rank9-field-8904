import Field8904.Cert

/-! Block 46 of 81: entries `243·46` to `243·46 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b46_00 : (List.range' (243 * 46 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b46_01 : (List.range' (243 * 46 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b46_02 : (List.range' (243 * 46 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b46_03 : (List.range' (243 * 46 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b46_04 : (List.range' (243 * 46 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b46_05 : (List.range' (243 * 46 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b46_06 : (List.range' (243 * 46 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b46_07 : (List.range' (243 * 46 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b46_08 : (List.range' (243 * 46 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b46_09 : (List.range' (243 * 46 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b46_10 : (List.range' (243 * 46 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b46_11 : (List.range' (243 * 46 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b46_12 : (List.range' (243 * 46 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b46_13 : (List.range' (243 * 46 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b46_14 : (List.range' (243 * 46 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b46_15 : (List.range' (243 * 46 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b46_16 : (List.range' (243 * 46 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b46_17 : (List.range' (243 * 46 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b46_18 : (List.range' (243 * 46 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b46_19 : (List.range' (243 * 46 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b46_20 : (List.range' (243 * 46 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b46_21 : (List.range' (243 * 46 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b46_22 : (List.range' (243 * 46 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b46_23 : (List.range' (243 * 46 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b46_24 : (List.range' (243 * 46 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b46_25 : (List.range' (243 * 46 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b46_26 : (List.range' (243 * 46 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk46 : (List.range' (243 * 46) 243).all fB = true :=
  all_blocks (243 * 46) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b46_00
    | 1, _ => b46_01
    | 2, _ => b46_02
    | 3, _ => b46_03
    | 4, _ => b46_04
    | 5, _ => b46_05
    | 6, _ => b46_06
    | 7, _ => b46_07
    | 8, _ => b46_08
    | 9, _ => b46_09
    | 10, _ => b46_10
    | 11, _ => b46_11
    | 12, _ => b46_12
    | 13, _ => b46_13
    | 14, _ => b46_14
    | 15, _ => b46_15
    | 16, _ => b46_16
    | 17, _ => b46_17
    | 18, _ => b46_18
    | 19, _ => b46_19
    | 20, _ => b46_20
    | 21, _ => b46_21
    | 22, _ => b46_22
    | 23, _ => b46_23
    | 24, _ => b46_24
    | 25, _ => b46_25
    | 26, _ => b46_26
    | n + 27, h => absurd h (by omega)

end Field8904
