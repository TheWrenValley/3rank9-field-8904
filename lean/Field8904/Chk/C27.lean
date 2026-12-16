import Field8904.Cert

/-! Block 27 of 81: entries `243·27` to `243·27 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b27_00 : (List.range' (243 * 27 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b27_01 : (List.range' (243 * 27 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b27_02 : (List.range' (243 * 27 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b27_03 : (List.range' (243 * 27 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b27_04 : (List.range' (243 * 27 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b27_05 : (List.range' (243 * 27 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b27_06 : (List.range' (243 * 27 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b27_07 : (List.range' (243 * 27 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b27_08 : (List.range' (243 * 27 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b27_09 : (List.range' (243 * 27 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b27_10 : (List.range' (243 * 27 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b27_11 : (List.range' (243 * 27 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b27_12 : (List.range' (243 * 27 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b27_13 : (List.range' (243 * 27 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b27_14 : (List.range' (243 * 27 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b27_15 : (List.range' (243 * 27 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b27_16 : (List.range' (243 * 27 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b27_17 : (List.range' (243 * 27 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b27_18 : (List.range' (243 * 27 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b27_19 : (List.range' (243 * 27 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b27_20 : (List.range' (243 * 27 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b27_21 : (List.range' (243 * 27 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b27_22 : (List.range' (243 * 27 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b27_23 : (List.range' (243 * 27 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b27_24 : (List.range' (243 * 27 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b27_25 : (List.range' (243 * 27 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b27_26 : (List.range' (243 * 27 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk27 : (List.range' (243 * 27) 243).all fB = true :=
  all_blocks (243 * 27) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b27_00
    | 1, _ => b27_01
    | 2, _ => b27_02
    | 3, _ => b27_03
    | 4, _ => b27_04
    | 5, _ => b27_05
    | 6, _ => b27_06
    | 7, _ => b27_07
    | 8, _ => b27_08
    | 9, _ => b27_09
    | 10, _ => b27_10
    | 11, _ => b27_11
    | 12, _ => b27_12
    | 13, _ => b27_13
    | 14, _ => b27_14
    | 15, _ => b27_15
    | 16, _ => b27_16
    | 17, _ => b27_17
    | 18, _ => b27_18
    | 19, _ => b27_19
    | 20, _ => b27_20
    | 21, _ => b27_21
    | 22, _ => b27_22
    | 23, _ => b27_23
    | 24, _ => b27_24
    | 25, _ => b27_25
    | 26, _ => b27_26
    | n + 27, h => absurd h (by omega)

end Field8904
