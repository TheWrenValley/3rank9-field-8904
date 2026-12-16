import Field8904.Cert

/-! Block 44 of 81: entries `243·44` to `243·44 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b44_00 : (List.range' (243 * 44 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b44_01 : (List.range' (243 * 44 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b44_02 : (List.range' (243 * 44 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b44_03 : (List.range' (243 * 44 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b44_04 : (List.range' (243 * 44 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b44_05 : (List.range' (243 * 44 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b44_06 : (List.range' (243 * 44 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b44_07 : (List.range' (243 * 44 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b44_08 : (List.range' (243 * 44 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b44_09 : (List.range' (243 * 44 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b44_10 : (List.range' (243 * 44 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b44_11 : (List.range' (243 * 44 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b44_12 : (List.range' (243 * 44 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b44_13 : (List.range' (243 * 44 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b44_14 : (List.range' (243 * 44 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b44_15 : (List.range' (243 * 44 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b44_16 : (List.range' (243 * 44 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b44_17 : (List.range' (243 * 44 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b44_18 : (List.range' (243 * 44 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b44_19 : (List.range' (243 * 44 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b44_20 : (List.range' (243 * 44 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b44_21 : (List.range' (243 * 44 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b44_22 : (List.range' (243 * 44 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b44_23 : (List.range' (243 * 44 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b44_24 : (List.range' (243 * 44 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b44_25 : (List.range' (243 * 44 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b44_26 : (List.range' (243 * 44 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk44 : (List.range' (243 * 44) 243).all fB = true :=
  all_blocks (243 * 44) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b44_00
    | 1, _ => b44_01
    | 2, _ => b44_02
    | 3, _ => b44_03
    | 4, _ => b44_04
    | 5, _ => b44_05
    | 6, _ => b44_06
    | 7, _ => b44_07
    | 8, _ => b44_08
    | 9, _ => b44_09
    | 10, _ => b44_10
    | 11, _ => b44_11
    | 12, _ => b44_12
    | 13, _ => b44_13
    | 14, _ => b44_14
    | 15, _ => b44_15
    | 16, _ => b44_16
    | 17, _ => b44_17
    | 18, _ => b44_18
    | 19, _ => b44_19
    | 20, _ => b44_20
    | 21, _ => b44_21
    | 22, _ => b44_22
    | 23, _ => b44_23
    | 24, _ => b44_24
    | 25, _ => b44_25
    | 26, _ => b44_26
    | n + 27, h => absurd h (by omega)

end Field8904
