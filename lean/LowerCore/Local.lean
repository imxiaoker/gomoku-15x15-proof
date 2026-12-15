import LowerCore.Translate

/-! §6.3 的局部化。先取所有活跃支撑的并，再保留依赖域中已被黑占的点。 -/
namespace LB
open EV

variable {d j : Nat} {ix : Index} {c : Goal} {x w u t : PS}

def blocks (ix : Index) (x : PS) : List PS :=
  (parts x).filter fun b => !b.isEmpty && (supports ix).contains (norm b)

def baseUnion (ix : Index) (x : PS) : PS := sortPts (blocks ix x).flatten

def BuiltFrom (bs : List PS) (u : PS) : Prop :=
  ∀ p ∈ u, ∃ b, sortPts b = b ∧ b ⊆ u ∧ p ∈ b ∧ norm b ∈ bs

theorem mem_baseUnion {p : Pt} : p ∈ baseUnion ix x ↔
    ∃ b ∈ parts x, b ≠ [] ∧ norm b ∈ supports ix ∧ p ∈ b := by
  simp [baseUnion, blocks, and_assoc]

theorem baseUnion_sub (ix : Index) (x : PS) : baseUnion ix x ⊆ x := by
  intro p hp
  obtain ⟨b,hb,_,_,hq⟩ := mem_baseUnion.mp hp
  exact (mem_parts.mp hb).subset hq

theorem baseUnion_built (ix : Index) (hx : sortPts x = x) :
    BuiltFrom (supports ix) (baseUnion ix x) := by
  intro p hp
  obtain ⟨b,hb,ne,hk,hp⟩ := mem_baseUnion.mp hp
  exact ⟨b,sortPts_sublist hx (mem_parts.mp hb),
    fun _ hq => mem_baseUnion.mpr ⟨b,hb,ne,hk,hq⟩,hp,hk⟩

private theorem move_row {α : Type} {r : Std.HashMap PS (List α)} {f : Pt → α → α}
    {e : α} {bs : List PS} (keys : r.keys = bs)
    (ix : Index) (eq : supports ix = bs) (hx : sortPts x = x)
    (he : e ∈ active r f x) :
    ∃ p ∈ baseUnion ix x, ∀ t, sortPts t = t → baseUnion ix x ⊆ t → e ∈ active r f t := by
  obtain ⟨b,hb,ne,h,hh,rfl⟩ := active_iff.mp he
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ ne
  have sub : b ⊆ baseUnion ix x := fun _ hq =>
    mem_baseUnion.mpr ⟨b,hb,ne,by rw [eq, ← keys]; exact active_key hh,hq⟩
  exact ⟨p,sub hp,fun t ht hs => active_iff.mpr
    ⟨b,subset_parts ht (sortPts_sublist hx (mem_parts.mp hb)) (sub.trans hs),ne,h,hh,rfl⟩⟩

theorem base_nonempty (hx : sortPts x = x) (bad : ¬ Can ix c x w) : baseUnion ix x ≠ [] := by
  intro hn
  apply bad
  refine ⟨[],Or.inl rfl,?_⟩
  cases ix with
  | top r =>
    intro h hh
    obtain ⟨_,hp,_⟩ := move_row rfl (.top r) rfl hx hh
    rw [hn] at hp; contradiction
  | prev r =>
    intro e he
    obtain ⟨_,hp,_⟩ := move_row rfl (.prev r) rfl hx he
    rw [hn] at hp; contradiction

theorem post_local {v : PS} (model : Model d ix c) (hx : sortPts x = x)
    (ht : sortPts t = t) (hut : baseUnion ix x ⊆ t)
    (mono : ∀ p ∈ (makeNode ix (baseUnion ix x)).scope, p ∈ w → p ∈ v)
    (sep : Sep t w) (post : Post ix c t w) : Post ix c x v := by
  have ok (p : Pt) (hw : p ∈ w) : p ∉ baseUnion ix x := fun h => sep (hut h) hw
  have hs : sortPts (baseUnion ix x) = baseUnion ix x := sortPts_sortPts _
  cases ix with
  | top r =>
    intro h hh
    obtain ⟨_,_,move⟩ := move_row rfl (.top r) rfl hx hh
    obtain ⟨p,hp,hw⟩ := post h (move t ht hut)
    exact ⟨p,hp,mono p (mem_scopeOf.mpr ⟨⟨h,move _ hs (List.Subset.refl _),hp⟩,ok p hw⟩) hw⟩
  | prev r =>
    intro e he
    obtain ⟨_,_,move⟩ := move_row rfl (.prev r) rfl hx he
    refine passed_mon (model.child_mon he) w v ?_ (post e (move t ht hut))
    intro p hp hw
    exact mono p (mem_scopeOf.mpr
      ⟨⟨_,List.mem_map.mpr ⟨e,move _ hs (List.Subset.refl _),rfl⟩,hp⟩,ok p hw⟩) hw

theorem reply_sep {y : PS} (s : Sep x w) (hy : Reply x w y) : Sep x (y ++ w) := by
  intro p hp hw
  rcases List.mem_append.mp hw with h | h
  · rcases hy with rfl | ⟨q,hq,_,rfl⟩
    · contradiction
    · rw [List.mem_singleton.mp h] at hp; exact hq hp
  · exact s hp h

theorem can_local (model : Model d ix c) (hx : sortPts x = x) (ht : sortPts t = t)
    (hut : baseUnion ix x ⊆ t) (tx : t ⊆ x)
    (extra : ∀ p ∈ (makeNode ix (baseUnion ix x)).scope, p ∈ x → p ∈ t)
    (sep : Sep x w) (can : Can ix c t w) : Can ix c x w := by
  have st : Sep t w := fun _ hp => sep (tx hp)
  unfold Can at can ⊢
  rw [sep_diff sep]
  rw [sep_diff st] at can
  obtain ⟨y,hy,post⟩ := can
  have sy := reply_sep st hy
  by_cases yes : Reply x w y
  · exact ⟨y,yes,post_local model hx ht hut (fun _ _ h => h) sy post⟩
  refine ⟨[],Or.inl rfl,post_local model hx ht hut ?_ sy post⟩
  intro p hp hw
  rcases List.mem_append.mp hw with h | h
  · rcases hy with rfl | ⟨q,hq,hv,rfl⟩
    · contradiction
    · have eq := List.mem_singleton.mp h; subst p
      exact False.elim (yes (Or.inr ⟨q,fun h => hq (extra q hp h),hv,rfl⟩))
  · exact List.mem_append.mpr (.inr h)

/-- 一条规范坐标的候选记录。计算完备性只需保证这种形状全部受测。 -/
def Candidate (ix : Index) (j : Nat) (t : PS) : Prop :=
  sortPts t = t ∧ t.length ≤ j ∧ ∃ u, sortPts u = u ∧ u ≠ [] ∧
    BuiltFrom (supports ix) u ∧ u ⊆ t ∧ diff t u ⊆ (makeNode ix u).scope

theorem localization (model : Model d ix c) (hx : sortPts x = x)
    (len : x.length ≤ j) (sep : Sep x w) (bad : ¬ Can ix c x w) :
    ∃ t, Candidate ix j t ∧ t ⊆ x ∧
      ¬ Can ix c (norm t) (untr w (anchor t)) ∧ ¬ Can ix c (norm t) [] := by
  let u := baseUnion ix x
  let e := (makeNode ix u).scope
  let t := union u (inter x e)
  have su : sortPts u = u := sortPts_sortPts _
  have st : sortPts t = t := sortPts_sortPts _
  have ut : u ⊆ t := fun _ h => mem_union.mpr (.inl h)
  have tx : t ⊆ x := by
    intro p h
    rcases mem_union.mp h with hu | he
    · exact baseUnion_sub ix x hu
    · exact (mem_inter.mp he).1
  have rest : diff t u ⊆ e := by
    intro p hp
    obtain ⟨h,n⟩ := mem_diff.mp hp
    exact (mem_inter.mp ((mem_union.mp h).resolve_left n)).2
  have cand : Candidate ix j t := ⟨st, Nat.le_trans ((sorted_nd st).length_le_of_subset tx) len,
    u,su,base_nonempty hx bad,baseUnion_built ix hx,ut,rest⟩
  have bt : ¬ Can ix c t w := fun h => bad (can_local model hx st ut tx
    (fun _ he hp => mem_union.mpr (.inr (mem_inter.mpr ⟨hp,he⟩))) sep h)
  have bn : ¬ Can ix c (norm t) (untr w (anchor t)) := by
    intro can
    have sw : Sep t w := fun _ hp => sep (tx hp)
    exact bt (by simpa only [tr_untr] using can_tr (unshift_sep sw (anchor t)) can (anchor t))
  exact ⟨t,cand,tx,bn,fun h => bn (model.can_mon _ _ _ (by simp) h)⟩

end LB
