import Field8904.Cert

/-! Block 56 of 81: entries `243·56` to `243·56 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b56_00 : (List.range' (243 * 56 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b56_01 : (List.range' (243 * 56 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b56_02 : (List.range' (243 * 56 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b56_03 : (List.range' (243 * 56 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b56_04 : (List.range' (243 * 56 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b56_05 : (List.range' (243 * 56 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b56_06 : (List.range' (243 * 56 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b56_07 : (List.range' (243 * 56 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b56_08 : (List.range' (243 * 56 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b56_09 : (List.range' (243 * 56 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b56_10 : (List.range' (243 * 56 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b56_11 : (List.range' (243 * 56 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b56_12 : (List.range' (243 * 56 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b56_13 : (List.range' (243 * 56 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b56_14 : (List.range' (243 * 56 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b56_15 : (List.range' (243 * 56 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b56_16 : (List.range' (243 * 56 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b56_17 : (List.range' (243 * 56 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b56_18 : (List.range' (243 * 56 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b56_19 : (List.range' (243 * 56 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b56_20 : (List.range' (243 * 56 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b56_21 : (List.range' (243 * 56 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b56_22 : (List.range' (243 * 56 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b56_23 : (List.range' (243 * 56 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b56_24 : (List.range' (243 * 56 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b56_25 : (List.range' (243 * 56 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b56_26 : (List.range' (243 * 56 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk56 : (List.range' (243 * 56) 243).all fB = true :=
  all_blocks (243 * 56) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b56_00
    | 1, _ => b56_01
    | 2, _ => b56_02
    | 3, _ => b56_03
    | 4, _ => b56_04
    | 5, _ => b56_05
    | 6, _ => b56_06
    | 7, _ => b56_07
    | 8, _ => b56_08
    | 9, _ => b56_09
    | 10, _ => b56_10
    | 11, _ => b56_11
    | 12, _ => b56_12
    | 13, _ => b56_13
    | 14, _ => b56_14
    | 15, _ => b56_15
    | 16, _ => b56_16
    | 17, _ => b56_17
    | 18, _ => b56_18
    | 19, _ => b56_19
    | 20, _ => b56_20
    | 21, _ => b56_21
    | 22, _ => b56_22
    | 23, _ => b56_23
    | 24, _ => b56_24
    | 25, _ => b56_25
    | 26, _ => b56_26
    | n + 27, h => absurd h (by omega)

end Field8904
