import Field8904.Cert

/-! Block 43 of 81: entries `243·43` to `243·43 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b43_00 : (List.range' (243 * 43 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b43_01 : (List.range' (243 * 43 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b43_02 : (List.range' (243 * 43 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b43_03 : (List.range' (243 * 43 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b43_04 : (List.range' (243 * 43 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b43_05 : (List.range' (243 * 43 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b43_06 : (List.range' (243 * 43 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b43_07 : (List.range' (243 * 43 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b43_08 : (List.range' (243 * 43 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b43_09 : (List.range' (243 * 43 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b43_10 : (List.range' (243 * 43 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b43_11 : (List.range' (243 * 43 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b43_12 : (List.range' (243 * 43 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b43_13 : (List.range' (243 * 43 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b43_14 : (List.range' (243 * 43 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b43_15 : (List.range' (243 * 43 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b43_16 : (List.range' (243 * 43 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b43_17 : (List.range' (243 * 43 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b43_18 : (List.range' (243 * 43 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b43_19 : (List.range' (243 * 43 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b43_20 : (List.range' (243 * 43 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b43_21 : (List.range' (243 * 43 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b43_22 : (List.range' (243 * 43 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b43_23 : (List.range' (243 * 43 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b43_24 : (List.range' (243 * 43 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b43_25 : (List.range' (243 * 43 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b43_26 : (List.range' (243 * 43 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk43 : (List.range' (243 * 43) 243).all fB = true :=
  all_blocks (243 * 43) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b43_00
    | 1, _ => b43_01
    | 2, _ => b43_02
    | 3, _ => b43_03
    | 4, _ => b43_04
    | 5, _ => b43_05
    | 6, _ => b43_06
    | 7, _ => b43_07
    | 8, _ => b43_08
    | 9, _ => b43_09
    | 10, _ => b43_10
    | 11, _ => b43_11
    | 12, _ => b43_12
    | 13, _ => b43_13
    | 14, _ => b43_14
    | 15, _ => b43_15
    | 16, _ => b43_16
    | 17, _ => b43_17
    | 18, _ => b43_18
    | 19, _ => b43_19
    | 20, _ => b43_20
    | 21, _ => b43_21
    | 22, _ => b43_22
    | 23, _ => b43_23
    | 24, _ => b43_24
    | 25, _ => b43_25
    | 26, _ => b43_26
    | n + 27, h => absurd h (by omega)

end Field8904
