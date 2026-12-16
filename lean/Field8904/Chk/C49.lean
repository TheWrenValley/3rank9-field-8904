import Field8904.Cert

/-! Block 49 of 81: entries `243·49` to `243·49 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b49_00 : (List.range' (243 * 49 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b49_01 : (List.range' (243 * 49 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b49_02 : (List.range' (243 * 49 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b49_03 : (List.range' (243 * 49 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b49_04 : (List.range' (243 * 49 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b49_05 : (List.range' (243 * 49 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b49_06 : (List.range' (243 * 49 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b49_07 : (List.range' (243 * 49 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b49_08 : (List.range' (243 * 49 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b49_09 : (List.range' (243 * 49 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b49_10 : (List.range' (243 * 49 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b49_11 : (List.range' (243 * 49 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b49_12 : (List.range' (243 * 49 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b49_13 : (List.range' (243 * 49 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b49_14 : (List.range' (243 * 49 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b49_15 : (List.range' (243 * 49 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b49_16 : (List.range' (243 * 49 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b49_17 : (List.range' (243 * 49 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b49_18 : (List.range' (243 * 49 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b49_19 : (List.range' (243 * 49 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b49_20 : (List.range' (243 * 49 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b49_21 : (List.range' (243 * 49 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b49_22 : (List.range' (243 * 49 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b49_23 : (List.range' (243 * 49 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b49_24 : (List.range' (243 * 49 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b49_25 : (List.range' (243 * 49 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b49_26 : (List.range' (243 * 49 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk49 : (List.range' (243 * 49) 243).all fB = true :=
  all_blocks (243 * 49) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b49_00
    | 1, _ => b49_01
    | 2, _ => b49_02
    | 3, _ => b49_03
    | 4, _ => b49_04
    | 5, _ => b49_05
    | 6, _ => b49_06
    | 7, _ => b49_07
    | 8, _ => b49_08
    | 9, _ => b49_09
    | 10, _ => b49_10
    | 11, _ => b49_11
    | 12, _ => b49_12
    | 13, _ => b49_13
    | 14, _ => b49_14
    | 15, _ => b49_15
    | 16, _ => b49_16
    | 17, _ => b49_17
    | 18, _ => b49_18
    | 19, _ => b49_19
    | 20, _ => b49_20
    | 21, _ => b49_21
    | 22, _ => b49_22
    | 23, _ => b49_23
    | 24, _ => b49_24
    | 25, _ => b49_25
    | 26, _ => b49_26
    | n + 27, h => absurd h (by omega)

end Field8904
