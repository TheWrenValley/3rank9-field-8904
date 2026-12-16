import Field8904.Cert

/-! Block 51 of 81: entries `243·51` to `243·51 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b51_00 : (List.range' (243 * 51 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b51_01 : (List.range' (243 * 51 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b51_02 : (List.range' (243 * 51 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b51_03 : (List.range' (243 * 51 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b51_04 : (List.range' (243 * 51 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b51_05 : (List.range' (243 * 51 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b51_06 : (List.range' (243 * 51 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b51_07 : (List.range' (243 * 51 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b51_08 : (List.range' (243 * 51 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b51_09 : (List.range' (243 * 51 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b51_10 : (List.range' (243 * 51 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b51_11 : (List.range' (243 * 51 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b51_12 : (List.range' (243 * 51 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b51_13 : (List.range' (243 * 51 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b51_14 : (List.range' (243 * 51 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b51_15 : (List.range' (243 * 51 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b51_16 : (List.range' (243 * 51 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b51_17 : (List.range' (243 * 51 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b51_18 : (List.range' (243 * 51 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b51_19 : (List.range' (243 * 51 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b51_20 : (List.range' (243 * 51 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b51_21 : (List.range' (243 * 51 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b51_22 : (List.range' (243 * 51 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b51_23 : (List.range' (243 * 51 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b51_24 : (List.range' (243 * 51 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b51_25 : (List.range' (243 * 51 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b51_26 : (List.range' (243 * 51 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk51 : (List.range' (243 * 51) 243).all fB = true :=
  all_blocks (243 * 51) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b51_00
    | 1, _ => b51_01
    | 2, _ => b51_02
    | 3, _ => b51_03
    | 4, _ => b51_04
    | 5, _ => b51_05
    | 6, _ => b51_06
    | 7, _ => b51_07
    | 8, _ => b51_08
    | 9, _ => b51_09
    | 10, _ => b51_10
    | 11, _ => b51_11
    | 12, _ => b51_12
    | 13, _ => b51_13
    | 14, _ => b51_14
    | 15, _ => b51_15
    | 16, _ => b51_16
    | 17, _ => b51_17
    | 18, _ => b51_18
    | 19, _ => b51_19
    | 20, _ => b51_20
    | 21, _ => b51_21
    | 22, _ => b51_22
    | 23, _ => b51_23
    | 24, _ => b51_24
    | 25, _ => b51_25
    | 26, _ => b51_26
    | n + 27, h => absurd h (by omega)

end Field8904
