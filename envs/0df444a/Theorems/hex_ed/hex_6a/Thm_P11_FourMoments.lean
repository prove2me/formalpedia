-- Prove2me | Theorems.hex_ed.hex_6a.Thm_P11_FourMoments
-- name    : P11_FourMoments
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T21:49:39.22981+00:00
-- url     : https://prove2.me/theorems/ed6a9b67-7df5-5fdd-8c1f-981a2f421a31
-- title:
--   A sharp second-moment bound at mean six for integer values avoiding (4,8)
-- statement:
--   Let X be finite and c : X → ℤ take no value strictly between 4 and 8. Then ∑ c(x)² ≥ 12∑ c(x) − 32|X|. In particular, if ∑ c(x) = 6|X| then ∑ c(x)² ≥ 40|X|. Equality is attained on two points with values 4 and 8. Thus on a nonempty finite X, a function taking values only in {0,4,8,12} cannot have mean 6 and second raw moment 39 simultaneously.
-- source:
--   Historical P13 workbench B/p11-mod-four-moments/Code.lean, P13B.ModFourMoments.momentObstruction (SHA-256 d656bd386eff11520a60020a9f0fad8d15a5e610271c6e7c0540afead27aee88). Scope from PROOF-SCOPE.md. The general gap inequality and its equality witness extend the original obstruction.

import Definitions.hex_c8.hex_c5.Def_P11_FourMomentsModel

theorem P11_FourMoments : P11FourMoments.Statement := by sorry
