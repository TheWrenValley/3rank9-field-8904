import Field8904.Cert

/-! Block 77 of 81: entries `243·77` to `243·77 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b77_00 : (List.range' (243 * 77 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b77_01 : (List.range' (243 * 77 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b77_02 : (List.range' (243 * 77 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b77_03 : (List.range' (243 * 77 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b77_04 : (List.range' (243 * 77 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b77_05 : (List.range' (243 * 77 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b77_06 : (List.range' (243 * 77 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b77_07 : (List.range' (243 * 77 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b77_08 : (List.range' (243 * 77 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b77_09 : (List.range' (243 * 77 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b77_10 : (List.range' (243 * 77 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b77_11 : (List.range' (243 * 77 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b77_12 : (List.range' (243 * 77 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b77_13 : (List.range' (243 * 77 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b77_14 : (List.range' (243 * 77 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b77_15 : (List.range' (243 * 77 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b77_16 : (List.range' (243 * 77 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b77_17 : (List.range' (243 * 77 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b77_18 : (List.range' (243 * 77 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b77_19 : (List.range' (243 * 77 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b77_20 : (List.range' (243 * 77 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b77_21 : (List.range' (243 * 77 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b77_22 : (List.range' (243 * 77 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b77_23 : (List.range' (243 * 77 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b77_24 : (List.range' (243 * 77 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b77_25 : (List.range' (243 * 77 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b77_26 : (List.range' (243 * 77 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk77 : (List.range' (243 * 77) 243).all fB = true :=
  all_blocks (243 * 77) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b77_00
    | 1, _ => b77_01
    | 2, _ => b77_02
    | 3, _ => b77_03
    | 4, _ => b77_04
    | 5, _ => b77_05
    | 6, _ => b77_06
    | 7, _ => b77_07
    | 8, _ => b77_08
    | 9, _ => b77_09
    | 10, _ => b77_10
    | 11, _ => b77_11
    | 12, _ => b77_12
    | 13, _ => b77_13
    | 14, _ => b77_14
    | 15, _ => b77_15
    | 16, _ => b77_16
    | 17, _ => b77_17
    | 18, _ => b77_18
    | 19, _ => b77_19
    | 20, _ => b77_20
    | 21, _ => b77_21
    | 22, _ => b77_22
    | 23, _ => b77_23
    | 24, _ => b77_24
    | 25, _ => b77_25
    | 26, _ => b77_26
    | n + 27, h => absurd h (by omega)

end Field8904
