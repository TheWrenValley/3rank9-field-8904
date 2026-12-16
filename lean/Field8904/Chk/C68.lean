import Field8904.Cert

/-! Block 68 of 81: entries `243·68` to `243·68 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b68_00 : (List.range' (243 * 68 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b68_01 : (List.range' (243 * 68 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b68_02 : (List.range' (243 * 68 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b68_03 : (List.range' (243 * 68 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b68_04 : (List.range' (243 * 68 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b68_05 : (List.range' (243 * 68 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b68_06 : (List.range' (243 * 68 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b68_07 : (List.range' (243 * 68 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b68_08 : (List.range' (243 * 68 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b68_09 : (List.range' (243 * 68 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b68_10 : (List.range' (243 * 68 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b68_11 : (List.range' (243 * 68 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b68_12 : (List.range' (243 * 68 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b68_13 : (List.range' (243 * 68 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b68_14 : (List.range' (243 * 68 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b68_15 : (List.range' (243 * 68 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b68_16 : (List.range' (243 * 68 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b68_17 : (List.range' (243 * 68 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b68_18 : (List.range' (243 * 68 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b68_19 : (List.range' (243 * 68 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b68_20 : (List.range' (243 * 68 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b68_21 : (List.range' (243 * 68 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b68_22 : (List.range' (243 * 68 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b68_23 : (List.range' (243 * 68 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b68_24 : (List.range' (243 * 68 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b68_25 : (List.range' (243 * 68 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b68_26 : (List.range' (243 * 68 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk68 : (List.range' (243 * 68) 243).all fB = true :=
  all_blocks (243 * 68) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b68_00
    | 1, _ => b68_01
    | 2, _ => b68_02
    | 3, _ => b68_03
    | 4, _ => b68_04
    | 5, _ => b68_05
    | 6, _ => b68_06
    | 7, _ => b68_07
    | 8, _ => b68_08
    | 9, _ => b68_09
    | 10, _ => b68_10
    | 11, _ => b68_11
    | 12, _ => b68_12
    | 13, _ => b68_13
    | 14, _ => b68_14
    | 15, _ => b68_15
    | 16, _ => b68_16
    | 17, _ => b68_17
    | 18, _ => b68_18
    | 19, _ => b68_19
    | 20, _ => b68_20
    | 21, _ => b68_21
    | 22, _ => b68_22
    | 23, _ => b68_23
    | 24, _ => b68_24
    | 25, _ => b68_25
    | 26, _ => b68_26
    | n + 27, h => absurd h (by omega)

end Field8904
