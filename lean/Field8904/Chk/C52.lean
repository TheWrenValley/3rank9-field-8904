import Field8904.Cert

/-! Block 52 of 81: entries `243·52` to `243·52 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b52_00 : (List.range' (243 * 52 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b52_01 : (List.range' (243 * 52 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b52_02 : (List.range' (243 * 52 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b52_03 : (List.range' (243 * 52 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b52_04 : (List.range' (243 * 52 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b52_05 : (List.range' (243 * 52 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b52_06 : (List.range' (243 * 52 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b52_07 : (List.range' (243 * 52 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b52_08 : (List.range' (243 * 52 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b52_09 : (List.range' (243 * 52 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b52_10 : (List.range' (243 * 52 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b52_11 : (List.range' (243 * 52 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b52_12 : (List.range' (243 * 52 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b52_13 : (List.range' (243 * 52 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b52_14 : (List.range' (243 * 52 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b52_15 : (List.range' (243 * 52 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b52_16 : (List.range' (243 * 52 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b52_17 : (List.range' (243 * 52 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b52_18 : (List.range' (243 * 52 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b52_19 : (List.range' (243 * 52 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b52_20 : (List.range' (243 * 52 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b52_21 : (List.range' (243 * 52 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b52_22 : (List.range' (243 * 52 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b52_23 : (List.range' (243 * 52 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b52_24 : (List.range' (243 * 52 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b52_25 : (List.range' (243 * 52 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b52_26 : (List.range' (243 * 52 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk52 : (List.range' (243 * 52) 243).all fB = true :=
  all_blocks (243 * 52) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b52_00
    | 1, _ => b52_01
    | 2, _ => b52_02
    | 3, _ => b52_03
    | 4, _ => b52_04
    | 5, _ => b52_05
    | 6, _ => b52_06
    | 7, _ => b52_07
    | 8, _ => b52_08
    | 9, _ => b52_09
    | 10, _ => b52_10
    | 11, _ => b52_11
    | 12, _ => b52_12
    | 13, _ => b52_13
    | 14, _ => b52_14
    | 15, _ => b52_15
    | 16, _ => b52_16
    | 17, _ => b52_17
    | 18, _ => b52_18
    | 19, _ => b52_19
    | 20, _ => b52_20
    | 21, _ => b52_21
    | 22, _ => b52_22
    | 23, _ => b52_23
    | 24, _ => b52_24
    | 25, _ => b52_25
    | 26, _ => b52_26
    | n + 27, h => absurd h (by omega)

end Field8904
