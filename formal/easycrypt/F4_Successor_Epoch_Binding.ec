require import AllCore Int List.
require import F4_Successor_Admission.
require import F4_External_FreshQ_Criterion.

(* A successful recovery is a property of a selected, accepted epoch, not a
   licence to challenge an arbitrary later epoch. The earlier event criterion
   does not inspect ff_epoch_after of the challenge. Bind the challenge to the
   latest accepted, authenticated group transition in the supplied trace.
   This still assumes that the trace is complete and source-authenticated;
   it does not establish future membership safety or computational secrecy. *)

op f4_epoch_transition (e : f4_fresh_event) : bool =
  (e.`ff_kind = f4_kind_internal_commit \/
   e.`ff_kind = f4_kind_external_commit) /\
  e.`ff_accepted /\ e.`ff_authenticated /\
  e.`ff_epoch_before < e.`ff_epoch_after.

op f4_latest_epoch_matches
    (trace : f4_fresh_event list) (ch : f4_fresh_event) : bool =
  has (fun head =>
    f4_epoch_transition head /\ head.`ff_group = ch.`ff_group /\
    head.`ff_epoch_after = ch.`ff_epoch_after /\
    head.`ff_index < ch.`ff_index /\
    !has (fun later =>
      f4_epoch_transition later /\ later.`ff_group = ch.`ff_group /\
      head.`ff_index < later.`ff_index /\
      later.`ff_index < ch.`ff_index) trace) trace.

op f4_successor_epoch_scoped
    (trace : f4_fresh_event list) (ch : f4_fresh_event) : bool =
  f4_successor_freshq trace ch /\ f4_latest_epoch_matches trace ch.

lemma f4_c1_e2_e3_epoch_binding
    (exposure recovery honest ch : f4_fresh_event) :
  exposure.`ff_kind = f4_kind_corrupt =>
  exposure.`ff_index < recovery.`ff_index =>
  recovery.`ff_index < honest.`ff_index =>
  honest.`ff_index < ch.`ff_index =>
  honest.`ff_kind = f4_kind_internal_commit =>
  honest.`ff_group = ch.`ff_group =>
  honest.`ff_accepted => honest.`ff_authenticated =>
  honest.`ff_epoch_before < honest.`ff_epoch_after =>
  ch.`ff_epoch_after = honest.`ff_epoch_after =>
  f4_latest_epoch_matches [exposure; recovery; honest] ch.
proof.
  move=> hekind he01 he12 he23 hkind hgroup hacc hauth hepoch heq.
  rewrite /f4_latest_epoch_matches /f4_epoch_transition /=.
  by smt().
qed.

lemma f4_successor_base_epoch_scoped
    (exposure recovery honest ch : f4_fresh_event) :
  exposure.`ff_kind = f4_kind_corrupt =>
  exposure.`ff_index < recovery.`ff_index =>
  recovery.`ff_index < honest.`ff_index =>
  honest.`ff_index < ch.`ff_index =>
  honest.`ff_kind = f4_kind_internal_commit =>
  honest.`ff_group = ch.`ff_group =>
  honest.`ff_accepted => honest.`ff_authenticated =>
  honest.`ff_epoch_before < honest.`ff_epoch_after =>
  ch.`ff_epoch_after = honest.`ff_epoch_after =>
  f4_successor_freshq [exposure; recovery; honest] ch =>
  f4_successor_epoch_scoped [exposure; recovery; honest] ch.
proof.
  move=> hekind he01 he12 he23 hkind hgroup hacc hauth hepoch heq hfresh.
  rewrite /f4_successor_epoch_scoped hfresh.
  exact (f4_c1_e2_e3_epoch_binding exposure recovery honest ch
         hekind he01 he12 he23 hkind hgroup hacc hauth hepoch heq).
qed.

lemma f4_challenge_without_matching_head_is_not_admitted
    (trace : f4_fresh_event list) (ch : f4_fresh_event) :
  !f4_latest_epoch_matches trace ch =>
  !f4_successor_epoch_scoped trace ch.
proof.
  rewrite /f4_successor_epoch_scoped.
  by smt().
qed.

lemma f4_c1_e2_e3_rejects_unobserved_epoch
    (exposure recovery honest ch : f4_fresh_event) :
  exposure.`ff_kind = f4_kind_corrupt =>
  exposure.`ff_index < recovery.`ff_index =>
  recovery.`ff_index < honest.`ff_index =>
  honest.`ff_index < ch.`ff_index =>
  recovery.`ff_kind = f4_kind_internal_commit =>
  honest.`ff_kind = f4_kind_internal_commit =>
  recovery.`ff_group = ch.`ff_group =>
  honest.`ff_group = ch.`ff_group =>
  ch.`ff_epoch_after <> honest.`ff_epoch_after =>
  ch.`ff_epoch_after <> recovery.`ff_epoch_after =>
  !f4_successor_epoch_scoped [exposure; recovery; honest] ch.
proof.
  move=> hekind he01 he12 he23 hrkind hkind hrgroup hgroup
    hne_honest hne_recovery.
  rewrite /f4_successor_epoch_scoped /f4_latest_epoch_matches
    /f4_epoch_transition /=.
  by smt().
qed.
