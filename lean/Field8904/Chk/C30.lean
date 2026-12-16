import Field8904.Cert

/-! Block 30 of 81: entries `243·30` to `243·30 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b30_00 : (List.range' (243 * 30 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b30_01 : (List.range' (243 * 30 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b30_02 : (List.range' (243 * 30 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b30_03 : (List.range' (243 * 30 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b30_04 : (List.range' (243 * 30 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b30_05 : (List.range' (243 * 30 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b30_06 : (List.range' (243 * 30 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b30_07 : (List.range' (243 * 30 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b30_08 : (List.range' (243 * 30 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b30_09 : (List.range' (243 * 30 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b30_10 : (List.range' (243 * 30 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b30_11 : (List.range' (243 * 30 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b30_12 : (List.range' (243 * 30 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b30_13 : (List.range' (243 * 30 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b30_14 : (List.range' (243 * 30 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b30_15 : (List.range' (243 * 30 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b30_16 : (List.range' (243 * 30 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b30_17 : (List.range' (243 * 30 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b30_18 : (List.range' (243 * 30 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b30_19 : (List.range' (243 * 30 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b30_20 : (List.range' (243 * 30 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b30_21 : (List.range' (243 * 30 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b30_22 : (List.range' (243 * 30 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b30_23 : (List.range' (243 * 30 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b30_24 : (List.range' (243 * 30 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b30_25 : (List.range' (243 * 30 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b30_26 : (List.range' (243 * 30 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk30 : (List.range' (243 * 30) 243).all fB = true :=
  all_blocks (243 * 30) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b30_00
    | 1, _ => b30_01
    | 2, _ => b30_02
    | 3, _ => b30_03
    | 4, _ => b30_04
    | 5, _ => b30_05
    | 6, _ => b30_06
    | 7, _ => b30_07
    | 8, _ => b30_08
    | 9, _ => b30_09
    | 10, _ => b30_10
    | 11, _ => b30_11
    | 12, _ => b30_12
    | 13, _ => b30_13
    | 14, _ => b30_14
    | 15, _ => b30_15
    | 16, _ => b30_16
    | 17, _ => b30_17
    | 18, _ => b30_18
    | 19, _ => b30_19
    | 20, _ => b30_20
    | 21, _ => b30_21
    | 22, _ => b30_22
    | 23, _ => b30_23
    | 24, _ => b30_24
    | 25, _ => b30_25
    | 26, _ => b30_26
    | n + 27, h => absurd h (by omega)

end Field8904
