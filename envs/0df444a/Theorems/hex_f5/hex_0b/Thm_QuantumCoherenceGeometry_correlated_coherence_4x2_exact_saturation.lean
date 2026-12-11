-- Prove2me | Theorems.hex_f5.hex_0b.Thm_QuantumCoherenceGeometry_correlated_coherence_4x2_exact_saturation
-- name    : QuantumCoherenceGeometry.correlated_coherence_4x2_exact_saturation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:20:43.772886+00:00
-- url     : https://prove2.me/theorems/f50bd533-f7e3-5d4b-be90-8843793e76ae
-- title:
--   Correlated coherence 4x2 exact saturation: Theorem 24 (Thm 6.1a): Complete Hadamard-basis majorization and 4-delta = 1/8
-- statement:
--   Theorem 24 (Thm 6.1a): Complete Hadamard-basis majorization and 4-delta = 1/8
--       saturation certificate on d = 4, k = 2 (and all m-fold uniform replications
--       k = 2*m, m >= 1): directly from the 8 matrix entries P = [[8,4],[7,1],[6,2],[3,1]]
--       and target Q = [[9,3],[6,2],[6,2],[3,1]] (in 32*m-ths), certifies exact row and
--       column marginals, exact entrywise Int.natAbs L^1 sum = 4*m (= 1/8 of 32*m),
--       and ALL 8 sorted cumulative prefix sums (in 96*m-ths) of P <= p_H x c_H!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCoherenceGeometry.correlated_coherence_4x2_exact_saturation` from `src/lean/QuantumCoherenceGeometry.lean` (`ARR-2026-4JA8XQYJN39N6VKB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Coherence Resource-Theory Geometry: Conference-Matrix MIO/DIO l1-Amplification Laws, Real-vs.-Complex Separations, 1-vs.-0 DIO/SIO Distillation Ga", AIRR.SCIENCE record ARR-2026-4JA8XQYJN39N6VKB, https://airr.science/papers/ARR-2026-4JA8XQYJN39N6VKB/ — src/lean/QuantumCoherenceGeometry.lean#L489-L520

theorem QuantumCoherenceGeometry.correlated_coherence_4x2_exact_saturation (m : Int) (hm : 1 ≤ m) :
    let p00 := (8 : Int); let p01 := (4 : Int)
    let p10 := (7 : Int); let p11 := (1 : Int)
    let p20 := (6 : Int); let p21 := (2 : Int)
    let p30 := (3 : Int); let p31 := (1 : Int)
    -- Exact row marginals (32*q_H = [12, 8, 8, 4]) and column marginals (32*c_H = [24, 8]):
    m * (p00 + p01) = 12 * m ∧ m * (p10 + p11) = 8 * m ∧
    m * (p20 + p21) = 8 * m ∧ m * (p30 + p31) = 4 * m ∧
    m * (p00 + p10 + p20 + p30) = 24 * m ∧ m * (p01 + p11 + p21 + p31) = 8 * m ∧
    -- Exact entrywise L^1 distance via Int.natAbs against 32*(q_H x c_H) = [[9,3],[6,2],[6,2],[3,1]]:
    8 * (m * ((Int.natAbs (p00 - 9) : Int) + (Int.natAbs (p01 - 3) : Int) +
              (Int.natAbs (p10 - 6) : Int) + (Int.natAbs (p11 - 2) : Int) +
              (Int.natAbs (p20 - 6) : Int) + (Int.natAbs (p21 - 2) : Int) +
              (Int.natAbs (p30 - 3) : Int) + (Int.natAbs (p31 - 1) : Int))) = 32 * m ∧
    -- ALL 8 sorted prefix sums of 3*P (in 96*m-ths) <= sorted prefix sums of 96*(p_H x c_H)
    -- (sorted 3*P = [24, 21, 18, 12, 9, 6, 3, 3]; sorted 96*(p_H x c_H) = [24, 24, 24, 8, 8, 8, 0, 0]):
    m * (3 * p00) ≤ m * 24 ∧
    m * (3 * p00 + 3 * p10) ≤ m * (24 + 24) ∧
    m * (3 * p00 + 3 * p10 + 3 * p20) ≤ m * (24 + 24 + 24) ∧
    m * (3 * p00 + 3 * p10 + 3 * p20 + 3 * p01) ≤ m * (24 + 24 + 24 + 8) ∧
    m * (3 * p00 + 3 * p10 + 3 * p20 + 3 * p01 + 3 * p30) ≤ m * (24 + 24 + 24 + 8 + 8) ∧
    m * (3 * p00 + 3 * p10 + 3 * p20 + 3 * p01 + 3 * p30 + 3 * p21) ≤ m * (24 + 24 + 24 + 8 + 8 + 8) ∧
    m * (3 * p00 + 3 * p10 + 3 * p20 + 3 * p01 + 3 * p30 + 3 * p21 + 3 * p11) ≤ m * (24 + 24 + 24 + 8 + 8 + 8 + 0) ∧
    m * (3 * p00 + 3 * p10 + 3 * p20 + 3 * p01 + 3 * p30 + 3 * p21 + 3 * p11 + 3 * p31) = m * (24 + 24 + 24 + 8 + 8 + 8 + 0 + 0) := by sorry
