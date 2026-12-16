import Field8904.Cert

/-! Block 61 of 81: entries `243·61` to `243·61 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b61_00 : (List.range' (243 * 61 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b61_01 : (List.range' (243 * 61 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b61_02 : (List.range' (243 * 61 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b61_03 : (List.range' (243 * 61 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b61_04 : (List.range' (243 * 61 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b61_05 : (List.range' (243 * 61 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b61_06 : (List.range' (243 * 61 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b61_07 : (List.range' (243 * 61 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b61_08 : (List.range' (243 * 61 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b61_09 : (List.range' (243 * 61 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b61_10 : (List.range' (243 * 61 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b61_11 : (List.range' (243 * 61 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b61_12 : (List.range' (243 * 61 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b61_13 : (List.range' (243 * 61 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b61_14 : (List.range' (243 * 61 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b61_15 : (List.range' (243 * 61 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b61_16 : (List.range' (243 * 61 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b61_17 : (List.range' (243 * 61 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b61_18 : (List.range' (243 * 61 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b61_19 : (List.range' (243 * 61 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b61_20 : (List.range' (243 * 61 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b61_21 : (List.range' (243 * 61 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b61_22 : (List.range' (243 * 61 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b61_23 : (List.range' (243 * 61 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b61_24 : (List.range' (243 * 61 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b61_25 : (List.range' (243 * 61 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b61_26 : (List.range' (243 * 61 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk61 : (List.range' (243 * 61) 243).all fB = true :=
  all_blocks (243 * 61) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b61_00
    | 1, _ => b61_01
    | 2, _ => b61_02
    | 3, _ => b61_03
    | 4, _ => b61_04
    | 5, _ => b61_05
    | 6, _ => b61_06
    | 7, _ => b61_07
    | 8, _ => b61_08
    | 9, _ => b61_09
    | 10, _ => b61_10
    | 11, _ => b61_11
    | 12, _ => b61_12
    | 13, _ => b61_13
    | 14, _ => b61_14
    | 15, _ => b61_15
    | 16, _ => b61_16
    | 17, _ => b61_17
    | 18, _ => b61_18
    | 19, _ => b61_19
    | 20, _ => b61_20
    | 21, _ => b61_21
    | 22, _ => b61_22
    | 23, _ => b61_23
    | 24, _ => b61_24
    | 25, _ => b61_25
    | 26, _ => b61_26
    | n + 27, h => absurd h (by omega)

end Field8904
