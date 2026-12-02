-- Prove2me | Theorems.hex_f4.hex_cd.Thm_RegularPositiveNAECore_regular_positive_nae_factor_core
-- name    : RegularPositiveNAECore.regular_positive_nae_factor_core
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T13:58:08.559633+00:00
-- url     : https://prove2.me/theorems/f4cd594e-0cff-5be9-9d15-38487fa6d6a7
-- title:
--   Original P06, general Boolean correction, and regular positive NAE equivalence
-- statement:
--   Open candidate (NOTE:277; not a proved theorem and no originality claim). The proposition is the conjunction of two exact iff claims: the original P06 uniform CNF IPS assertion iff general uniform Boolean correction, and general uniform Boolean correction iff uniform correction for all-positive N(a,b,c)=a+b+c+ab+ac+bc products over connected, linear, 3-uniform, 4-regular hypergraphs. The original P06 statement uses an explicitly encoded CNF and an actual shared F₂ circuit C with one selected output o. That same output satisfies both formal identities C(x,0,0)=0 and C(x,F(x),B(x))=1; its semantic total degree and label-charged DAG encoding bits are bounded by one fixed polynomial in the CNF encoding length and n. The general correction statement bounds the shared coefficient DAG encoding and each coefficient output's semantic degree; the regular NAE statement has the same kind of uniform bound. In every uniform assertion, fixed polynomial exponent and coefficient are outside all instances. Hypergraphs use explicit ordered triples with pairwise distinct endpoints; repeated permutations cannot encode different edges, degree counts unordered edges once, and connectedness is imposed by the edge-crossing cut condition. The source regularization proof is incomplete, so the entire equivalence remains Open.
-- source:
--   NOTE:277, ips-to-regular-positive-nae-factor-core; source commit ebb73b45440d942cd7b502b0edee1edd3120eb4b; source records this regularization argument as incomplete.

import Definitions.hex_31.hex_62.Def_Def_RegularPositiveNAECore

theorem RegularPositiveNAECore.regular_positive_nae_factor_core : RegularPositiveNAECore.RegularPositiveNAEFactorCore := by sorry
