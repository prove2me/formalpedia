-- Prove2me | Theorems.hex_dc.hex_14.Thm_WeilConjectures_Etale_maximalIdeal_le_radical_map
-- name    : WeilConjectures.Etale.maximalIdeal_le_radical_map
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:54.553742+00:00
-- url     : https://prove2.me/theorems/dc14e1e9-b4a9-5ce2-861e-f80fc3ca2fb7
-- title:
--   $\mathfrak m_C\subseteq\sqrt{\mathfrak m_AC}$ for $C$ finite local
-- statement:
--   Let $A\to C$ be a finite map of local rings. Then $\mathfrak m_C$ is contained in the radical of $\mathfrak m_AC$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 36.20 (tag 00GT), p. 79. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open IsLocalRing
open scoped TensorProduct

theorem WeilConjectures.Etale.maximalIdeal_le_radical_map
    (A C : Type) [CommRing A] [IsLocalRing A] [CommRing C] [IsLocalRing C] [Algebra A C]
    [Module.Finite A C] :
    maximalIdeal C ≤ ((maximalIdeal A).map (algebraMap A C)).radical := by sorry
