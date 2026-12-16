import Field8904.Cert

/-! Block 60 of 81: entries `243·60` to `243·60 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b60_00 : (List.range' (243 * 60 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b60_01 : (List.range' (243 * 60 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b60_02 : (List.range' (243 * 60 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b60_03 : (List.range' (243 * 60 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b60_04 : (List.range' (243 * 60 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b60_05 : (List.range' (243 * 60 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b60_06 : (List.range' (243 * 60 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b60_07 : (List.range' (243 * 60 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b60_08 : (List.range' (243 * 60 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b60_09 : (List.range' (243 * 60 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b60_10 : (List.range' (243 * 60 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b60_11 : (List.range' (243 * 60 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b60_12 : (List.range' (243 * 60 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b60_13 : (List.range' (243 * 60 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b60_14 : (List.range' (243 * 60 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b60_15 : (List.range' (243 * 60 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b60_16 : (List.range' (243 * 60 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b60_17 : (List.range' (243 * 60 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b60_18 : (List.range' (243 * 60 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b60_19 : (List.range' (243 * 60 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b60_20 : (List.range' (243 * 60 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b60_21 : (List.range' (243 * 60 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b60_22 : (List.range' (243 * 60 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b60_23 : (List.range' (243 * 60 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b60_24 : (List.range' (243 * 60 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b60_25 : (List.range' (243 * 60 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b60_26 : (List.range' (243 * 60 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk60 : (List.range' (243 * 60) 243).all fB = true :=
  all_blocks (243 * 60) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b60_00
    | 1, _ => b60_01
    | 2, _ => b60_02
    | 3, _ => b60_03
    | 4, _ => b60_04
    | 5, _ => b60_05
    | 6, _ => b60_06
    | 7, _ => b60_07
    | 8, _ => b60_08
    | 9, _ => b60_09
    | 10, _ => b60_10
    | 11, _ => b60_11
    | 12, _ => b60_12
    | 13, _ => b60_13
    | 14, _ => b60_14
    | 15, _ => b60_15
    | 16, _ => b60_16
    | 17, _ => b60_17
    | 18, _ => b60_18
    | 19, _ => b60_19
    | 20, _ => b60_20
    | 21, _ => b60_21
    | 22, _ => b60_22
    | 23, _ => b60_23
    | 24, _ => b60_24
    | 25, _ => b60_25
    | 26, _ => b60_26
    | n + 27, h => absurd h (by omega)

end Field8904
