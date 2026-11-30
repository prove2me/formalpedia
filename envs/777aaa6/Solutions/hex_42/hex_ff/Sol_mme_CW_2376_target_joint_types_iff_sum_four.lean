-- Prove2me | solution 1 for mme_CW_2376_target_joint_types_iff_sum_four
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-08-24T22:40:34.189219+00:00
-- url     : https://prove2.me/submissions/0d23d0fb-69f1-4ec2-b70d-a567d0e4627b

import Definitions.hex_d5.hex_c0.Def_mme_CW_2376_joint_profile_table

open MME

set_option autoImplicit false
set_option maxRecDepth 10000

theorem solution
    (sigma : Fin 3 → Fin 5) :
    sigma ∈ cw2376TargetJointTypes ↔
      (sigma 0).val + (sigma 1).val + (sigma 2).val = 4 := by
  revert sigma
  decide
