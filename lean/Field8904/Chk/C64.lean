import Field8904.Cert

/-! Block 64 of 81: entries `243·64` to `243·64 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b64_00 : (List.range' (243 * 64 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b64_01 : (List.range' (243 * 64 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b64_02 : (List.range' (243 * 64 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b64_03 : (List.range' (243 * 64 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b64_04 : (List.range' (243 * 64 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b64_05 : (List.range' (243 * 64 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b64_06 : (List.range' (243 * 64 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b64_07 : (List.range' (243 * 64 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b64_08 : (List.range' (243 * 64 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b64_09 : (List.range' (243 * 64 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b64_10 : (List.range' (243 * 64 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b64_11 : (List.range' (243 * 64 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b64_12 : (List.range' (243 * 64 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b64_13 : (List.range' (243 * 64 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b64_14 : (List.range' (243 * 64 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b64_15 : (List.range' (243 * 64 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b64_16 : (List.range' (243 * 64 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b64_17 : (List.range' (243 * 64 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b64_18 : (List.range' (243 * 64 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b64_19 : (List.range' (243 * 64 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b64_20 : (List.range' (243 * 64 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b64_21 : (List.range' (243 * 64 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b64_22 : (List.range' (243 * 64 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b64_23 : (List.range' (243 * 64 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b64_24 : (List.range' (243 * 64 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b64_25 : (List.range' (243 * 64 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b64_26 : (List.range' (243 * 64 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk64 : (List.range' (243 * 64) 243).all fB = true :=
  all_blocks (243 * 64) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b64_00
    | 1, _ => b64_01
    | 2, _ => b64_02
    | 3, _ => b64_03
    | 4, _ => b64_04
    | 5, _ => b64_05
    | 6, _ => b64_06
    | 7, _ => b64_07
    | 8, _ => b64_08
    | 9, _ => b64_09
    | 10, _ => b64_10
    | 11, _ => b64_11
    | 12, _ => b64_12
    | 13, _ => b64_13
    | 14, _ => b64_14
    | 15, _ => b64_15
    | 16, _ => b64_16
    | 17, _ => b64_17
    | 18, _ => b64_18
    | 19, _ => b64_19
    | 20, _ => b64_20
    | 21, _ => b64_21
    | 22, _ => b64_22
    | 23, _ => b64_23
    | 24, _ => b64_24
    | 25, _ => b64_25
    | 26, _ => b64_26
    | n + 27, h => absurd h (by omega)

end Field8904
