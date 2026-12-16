import Field8904.Cert

/-! Block 80 of 81: entries `243·80` to `243·80 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b80_00 : (List.range' (243 * 80 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b80_01 : (List.range' (243 * 80 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b80_02 : (List.range' (243 * 80 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b80_03 : (List.range' (243 * 80 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b80_04 : (List.range' (243 * 80 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b80_05 : (List.range' (243 * 80 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b80_06 : (List.range' (243 * 80 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b80_07 : (List.range' (243 * 80 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b80_08 : (List.range' (243 * 80 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b80_09 : (List.range' (243 * 80 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b80_10 : (List.range' (243 * 80 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b80_11 : (List.range' (243 * 80 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b80_12 : (List.range' (243 * 80 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b80_13 : (List.range' (243 * 80 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b80_14 : (List.range' (243 * 80 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b80_15 : (List.range' (243 * 80 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b80_16 : (List.range' (243 * 80 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b80_17 : (List.range' (243 * 80 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b80_18 : (List.range' (243 * 80 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b80_19 : (List.range' (243 * 80 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b80_20 : (List.range' (243 * 80 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b80_21 : (List.range' (243 * 80 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b80_22 : (List.range' (243 * 80 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b80_23 : (List.range' (243 * 80 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b80_24 : (List.range' (243 * 80 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b80_25 : (List.range' (243 * 80 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b80_26 : (List.range' (243 * 80 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk80 : (List.range' (243 * 80) 243).all fB = true :=
  all_blocks (243 * 80) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b80_00
    | 1, _ => b80_01
    | 2, _ => b80_02
    | 3, _ => b80_03
    | 4, _ => b80_04
    | 5, _ => b80_05
    | 6, _ => b80_06
    | 7, _ => b80_07
    | 8, _ => b80_08
    | 9, _ => b80_09
    | 10, _ => b80_10
    | 11, _ => b80_11
    | 12, _ => b80_12
    | 13, _ => b80_13
    | 14, _ => b80_14
    | 15, _ => b80_15
    | 16, _ => b80_16
    | 17, _ => b80_17
    | 18, _ => b80_18
    | 19, _ => b80_19
    | 20, _ => b80_20
    | 21, _ => b80_21
    | 22, _ => b80_22
    | 23, _ => b80_23
    | 24, _ => b80_24
    | 25, _ => b80_25
    | 26, _ => b80_26
    | n + 27, h => absurd h (by omega)

end Field8904
