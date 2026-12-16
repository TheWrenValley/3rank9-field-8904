import Field8904.Cert

/-! Block 5 of 81: entries `243·5` to `243·5 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b05_00 : (List.range' (243 * 5 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b05_01 : (List.range' (243 * 5 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b05_02 : (List.range' (243 * 5 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b05_03 : (List.range' (243 * 5 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b05_04 : (List.range' (243 * 5 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b05_05 : (List.range' (243 * 5 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b05_06 : (List.range' (243 * 5 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b05_07 : (List.range' (243 * 5 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b05_08 : (List.range' (243 * 5 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b05_09 : (List.range' (243 * 5 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b05_10 : (List.range' (243 * 5 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b05_11 : (List.range' (243 * 5 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b05_12 : (List.range' (243 * 5 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b05_13 : (List.range' (243 * 5 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b05_14 : (List.range' (243 * 5 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b05_15 : (List.range' (243 * 5 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b05_16 : (List.range' (243 * 5 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b05_17 : (List.range' (243 * 5 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b05_18 : (List.range' (243 * 5 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b05_19 : (List.range' (243 * 5 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b05_20 : (List.range' (243 * 5 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b05_21 : (List.range' (243 * 5 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b05_22 : (List.range' (243 * 5 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b05_23 : (List.range' (243 * 5 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b05_24 : (List.range' (243 * 5 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b05_25 : (List.range' (243 * 5 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b05_26 : (List.range' (243 * 5 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk05 : (List.range' (243 * 5) 243).all fB = true :=
  all_blocks (243 * 5) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b05_00
    | 1, _ => b05_01
    | 2, _ => b05_02
    | 3, _ => b05_03
    | 4, _ => b05_04
    | 5, _ => b05_05
    | 6, _ => b05_06
    | 7, _ => b05_07
    | 8, _ => b05_08
    | 9, _ => b05_09
    | 10, _ => b05_10
    | 11, _ => b05_11
    | 12, _ => b05_12
    | 13, _ => b05_13
    | 14, _ => b05_14
    | 15, _ => b05_15
    | 16, _ => b05_16
    | 17, _ => b05_17
    | 18, _ => b05_18
    | 19, _ => b05_19
    | 20, _ => b05_20
    | 21, _ => b05_21
    | 22, _ => b05_22
    | 23, _ => b05_23
    | 24, _ => b05_24
    | 25, _ => b05_25
    | 26, _ => b05_26
    | n + 27, h => absurd h (by omega)

end Field8904
