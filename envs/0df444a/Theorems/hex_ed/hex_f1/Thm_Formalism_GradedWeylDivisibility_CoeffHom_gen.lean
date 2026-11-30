-- Prove2me | Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
-- name    : Formalism.GradedWeylDivisibility.CoeffHom.gen
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T20:49:23.654631+00:00
-- url     : https://prove2.me/theorems/edf132c1-1880-4e83-933e-d454b287f229
-- title:
--   Coeff Hom: gen
-- statement:
--   The Coeff Hom construction uses the gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GradedWeylDivisibility/FockSpaceTableaux/RowDivStable.lean#L62-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GradedWeylDivisibility/FockSpaceTableaux/RowDivStable.lean#L62-L83

import Definitions.hex_6e.hex_60.Def_Formalism_GradedWeylDivisibility_StatementA
import Definitions.hex_67.hex_1a.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LRowdivLemmas
import Definitions.hex_43.hex_a2.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_RowDivStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.GradedWeylDivisibility

theorem Formalism.GradedWeylDivisibility.CoeffHom.gen {R : Type*} [CommRing R] {r n : ℕ} (a b : Fin r) (v : Fin r × Fin n) :
    CoeffHom (Polynomial.C (X v) +
      (if v.1 = b then Polynomial.X * Polynomial.C (X (a, v.2)) else 0) :
        Polynomial (MvPolynomial (Fin r × Fin n) R)) (colW r n v) := by sorry
