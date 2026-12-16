import Field8904.Cert

/-! Block 34 of 81: entries `243·34` to `243·34 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b34_00 : (List.range' (243 * 34 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b34_01 : (List.range' (243 * 34 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b34_02 : (List.range' (243 * 34 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b34_03 : (List.range' (243 * 34 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b34_04 : (List.range' (243 * 34 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b34_05 : (List.range' (243 * 34 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b34_06 : (List.range' (243 * 34 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b34_07 : (List.range' (243 * 34 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b34_08 : (List.range' (243 * 34 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b34_09 : (List.range' (243 * 34 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b34_10 : (List.range' (243 * 34 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b34_11 : (List.range' (243 * 34 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b34_12 : (List.range' (243 * 34 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b34_13 : (List.range' (243 * 34 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b34_14 : (List.range' (243 * 34 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b34_15 : (List.range' (243 * 34 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b34_16 : (List.range' (243 * 34 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b34_17 : (List.range' (243 * 34 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b34_18 : (List.range' (243 * 34 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b34_19 : (List.range' (243 * 34 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b34_20 : (List.range' (243 * 34 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b34_21 : (List.range' (243 * 34 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b34_22 : (List.range' (243 * 34 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b34_23 : (List.range' (243 * 34 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b34_24 : (List.range' (243 * 34 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b34_25 : (List.range' (243 * 34 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b34_26 : (List.range' (243 * 34 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk34 : (List.range' (243 * 34) 243).all fB = true :=
  all_blocks (243 * 34) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b34_00
    | 1, _ => b34_01
    | 2, _ => b34_02
    | 3, _ => b34_03
    | 4, _ => b34_04
    | 5, _ => b34_05
    | 6, _ => b34_06
    | 7, _ => b34_07
    | 8, _ => b34_08
    | 9, _ => b34_09
    | 10, _ => b34_10
    | 11, _ => b34_11
    | 12, _ => b34_12
    | 13, _ => b34_13
    | 14, _ => b34_14
    | 15, _ => b34_15
    | 16, _ => b34_16
    | 17, _ => b34_17
    | 18, _ => b34_18
    | 19, _ => b34_19
    | 20, _ => b34_20
    | 21, _ => b34_21
    | 22, _ => b34_22
    | 23, _ => b34_23
    | 24, _ => b34_24
    | 25, _ => b34_25
    | 26, _ => b34_26
    | n + 27, h => absurd h (by omega)

end Field8904
