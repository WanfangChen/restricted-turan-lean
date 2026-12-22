# 37(1) 与 37(2) 主定理速查

两篇各有 7 条原创主定理。第二篇另有 2 条命题。下表给出 TeX 标签和行号，以及包含各项结论的 Lean 定理。正文中的“充分大”用具体阈值表达，阈值只需充分，未要求最优。

打开对应的 .lean 文件并跳到所列行号，可查看原始证明。下半部分直接摘录 Lean 输出的类型，包括参数和所有前提。原始日志中可按完整名称搜索依赖记录。

**核验范围**　14 条原创主定理及第二篇两条命题均通过 Lean 核心复验。两篇的全部编号结论均已核验。第一篇的 t:exp 以及引言中的 Brouwer 定理、书图定理与奇圈定理已完成。一般线性核心的精确上界已核验。

## 第一篇 · [Paper37A.lean](Paper37A.lean)

| TeX 标签 | 原稿行 | 结论 | 证明入口及其源码行号 |
|---|---:|---|---|
| `t:pend` | 163 | F₅ 的五个悬挂位置与共同极值族 | [`Pend.main`](Paper37A.lean#L3837)（3837） |
| `t:4` | 182 | 四元广义三角形的精确受限极值数 | [`Frame4.exact_four`](Paper37A.lean#L15732)（15732） |
| `t:pendmany` | 194 | 三元、四元多悬挂扩张的极值数和全部取等情形 | [`Many.pendmany`](Paper37A.lean#L8049)（8049）、[`Root4.pendmany`](Paper37A.lean#L14409)（14409） |
| `t:fan` | 244 | 全部 k≥r≥3 的扇形扩张 | [`ManyParts.fan_exact`](Paper37A.lean#L34340)（34340） |
| `t:matchingcore` | 261 | 两条不交三元边构成的匹配核心 | [`ManyParts.Match.matchingcore`](Paper37A.lean#L40111)（40111） |
| `t:chain` | 296 | 任意 q≥2 的三元和四元奇链 | [`LongChain.exact_three`](Paper37A.lean#L5782)（5782）、[`ChainFour.exact_four`](Paper37A.lean#L17646)（17646） |
| `t:clique` | 319 | 全部 k≥r≥3 的完全图扩张 | [`ManyParts.clique_exact`](Paper37A.lean#L35937)（35937） |

## 第二篇 · [Paper37B.lean](Paper37B.lean)

| TeX 标签 | 原稿行 | 结论 | 证明入口及其源码行号 |
|---|---:|---|---|
| `t:fano` | 129 | Fano 平面的精确值及同构唯一性 | [`W3.Plane.fano`](Paper37B.lean#L25651)（25651）、[`W3.Plane.unique`](Paper37B.lean#L25880)（25880） |
| `t:b33` | 152 | 三元书图的精确值、取等结构及损失 | [`B3.Upper.b33`](Paper37B.lean#L28476)（28476）、[`B3.Upper.classification`](Paper37B.lean#L28694)（28694）、[`B3.Upper.asymptotic`](Paper37B.lean#L28534)（28534） |
| `t:bookfour` | 181 | 四页书图的精确值和最优分拆 | [`B4.Proof.bookfour`](Paper37B.lean#L33613)（33613）、[`B4.optimum`](Paper37B.lean#L948)（948） |
| `t:b43` | 198 | 三页书图的下界、二次修正量及三次损失 | [`B43.Upper.b43`](Paper37B.lean#L22355)（22355） |
| `t:odd` | 217 | 任意 ℓ≥2 的精确值、取等结构及渐近损失 | [`OddSets.Parity.exact_odd`](Paper37B.lean#L20204)（20204）、[`OddSets.Parity.equality`](Paper37B.lean#L20217)（20217）、[`OddSets.Parity.asymptotic`](Paper37B.lean#L20423)（20423） |
| `t:weakwitt` | 249 | 五元与六元 Witt 设计的两种限制 | [`FiveTransfer.weakwitt_five`](Paper37B.lean#L17646)（17646）、[`SixTransfer.weakwitt_six`](Paper37B.lean#L15168)（15168）、[`SixTransfer.wittformula`](Paper37B.lean#L15162)（15162） |
| `t:multi2` | 1185 | 顶点不交副本的三条公式 | [`Join.Upper.multi_plane`](Paper37B.lean#L36252)（36252）、[`Join.Upper.multi_43`](Paper37B.lean#L37844)（37844）、[`Join.Upper.multi_44`](Paper37B.lean#L36651)（36651） |
| `p:wittformula` | 1060 | 两种六元限制的有限修正公式 | [`SixTransfer.wittformula`](Paper37B.lean#L15162)（15162） |
| `p:pend` | 1146 | 五类禁图的逐次悬挂扩张 | [`Pendant.pend_fano`](Paper37B.lean#L6608)（6608）、[`Pendant.pend_book`](Paper37B.lean#L7396)（7396）、[`Pendant.pend`](Paper37B.lean#L4842)（4842）、[`Paint.pend_generalized`](Paper37B.lean#L9227)（9227） |

两篇共用的 `l:cost` 另见 [Paper37Cost.lean](Paper37Cost.lean) 第 178、206 行。第一篇的 `l:two` 子列结论见 [Paper37A.lean](Paper37A.lean) 第 41950、41957 行。

## Lean 实际检查的定理类型

在以下类型中，`hn` 通常是论文的规模条件。第一篇中 p=k−2，t=r−2。第二篇 `Join` 的 s 是副本数减一。表示取等情形的定理会显式量化候选超图及极值条件。

### t:pend · F₅ 的五个悬挂位置与共同极值族

Paper37A.log 第 28 行，依赖 `propext`、`Classical.choice`、`Quot.sound`。

```lean
Pend.main (n : ℕ) (hn : 10 ^ 25 ≤ n) :
  Turan.ex 3 n S3.F5 = S3.target n ∧
    ∀ (i : Fin 5),
      Turan.ex 3 n (S3.pendant i) = Turan.ex 3 n S3.F5 ∧
        ∀ (W : Type) [inst : Fintype W] [inst_1 : DecidableEq W],
          Fintype.card W = n → ∀ (G : Turan.Graph W), Pend.Extremal (S3.pendant i) G ↔ Pend.Extremal S3.F5 G
```

### t:4 · 四元广义三角形的精确受限极值数

Paper37A.log 第 220 行，依赖 `propext`、`Classical.choice`、`Quot.sound`。

```lean
Frame4.exact_four (n : ℕ) (hn : Frame4.cutoff [] ≤ n) : Turan.ex 4 n S4.Triangle = S4.Q4 (n - 1)
```

### t:pendmany · 三元、四元多悬挂扩张的极值数和全部取等情形

Paper37A.log 第 69 行，依赖 `propext`、`Classical.choice`、`Quot.sound`。

```lean
Many.pendmany {L : List ℕ} (n d : ℕ) (hv : Many.Valid 5 L) (hm : Many.Minima L d) (hn : Many.largeN L ≤ n) :
  Turan.ex 3 n (Many.ordinary L) = S3.t3 n ∧
    (Turan.ex 3 n (Many.restricted L) = if d = 0 then Turan.ex 3 n S3.F5 else Many.target n d) ∧
      ∀ (W : Type) [inst : Fintype W] [inst_1 : DecidableEq W],
        Fintype.card W = n →
          ∀ (G : Turan.Graph W),
            (Pend.Extremal (Many.ordinary L) G ↔ Many.Complete G) ∧
              (Pend.Extremal (Many.restricted L) G ↔ if d = 0 then StrongBound.Canonical G else Many.Fixed G d)
```

Paper37A.log 第 187 行，依赖 `propext`、`Classical.choice`、`Quot.sound`。

```lean
Root4.pendmany {L : List ℕ} (n d : ℕ) (hv : Quad.Valid 7 L) (hc : Quad.Minima L d) (hn : Root4.threshold L ≤ n) :
  Turan.ex 4 n (Quad.ordinary L) = S4.t4 n ∧
    (Turan.ex 4 n (Quad.restricted L) = if d = 0 then Turan.ex 4 n S4.Triangle else Quad.target n d) ∧
      ∀ (V : Type) [inst : Fintype V] [inst_1 : DecidableEq V] (H : Turan.Graph V),
        Fintype.card V = n →
          Turan.Uniform H 4 →
            (Quad.ordinary L V H ∧ Finset.card H = Turan.ex 4 n (Quad.ordinary L) ↔ Frame4.Complete H) ∧
              (Quad.restricted L V H ∧ Finset.card H = Turan.ex 4 n (Quad.restricted L) ↔
                if d = 0 then S4.Triangle V H ∧ Finset.card H = Turan.ex 4 n S4.Triangle else Root4.Fixed H d)
```

### t:fan · 全部 k≥r≥3 的扇形扩张

Paper37A.log 第 691 行，依赖 `propext`、`Classical.choice`、`Quot.sound`。

```lean
ManyParts.fan_exact (p t n : ℕ) (ht : 1 ≤ t) (hp : t ≤ p)
  (hn : (if p = t then ManyParts.fanStart t else ManyParts.fanOffStart p t) ≤ n) :
  Turan.ex (t + 2) n (ManyParts.restricted (p + 2) 1) =
    if p = t then ManyParts.turan (t + 2) (t + 2) (n - 1) + ManyParts.diagonalAdd t (n - 1)
    else ManyParts.Balance.answer p t 1 (n - 1)
```

### t:matchingcore · 两条不交三元边构成的匹配核心

Paper37A.log 第 796 行，依赖 `propext`、`Classical.choice`、`Quot.sound`。

```lean
ManyParts.Match.matchingcore (n : ℕ) (hn : ManyParts.Match.matchingStart ≤ n) :
  Turan.ex 3 n M6.Matching = M6.target (n - 1)
```

### t:chain · 任意 q≥2 的三元和四元奇链

Paper37A.log 第 39 行，依赖 `propext`、`Classical.choice`、`Quot.sound`。

```lean
LongChain.exact_three (q n : ℕ) (hq : 2 ≤ q) (hn : LongChain.cutoff q ≤ n) :
  Turan.ex 3 n (Chains.Odd 3 q) = S3.t3 (n - 1) - 2 * (n - 1) / 3 + 4
```

Paper37A.log 第 243 行，依赖 `propext`、`Classical.choice`、`Quot.sound`。

```lean
ChainFour.exact_four (q n : ℕ) (hq : 2 ≤ q) (hn : ChainFour.cutoff q ≤ n) :
  Turan.ex 4 n (Chains.Odd 4 q) = S4.Q4 (n - 1)
```

### t:clique · 全部 k≥r≥3 的完全图扩张

Paper37A.log 第 726 行，依赖 `propext`、`Classical.choice`、`Quot.sound`。

```lean
ManyParts.clique_exact (p t n : ℕ) (ht : 1 ≤ t) (hp : t ≤ p)
  (hn : (if p = t then ManyParts.cliqueStart t + 10 ^ 100 else ManyParts.cliqueOffStart p t) ≤ n) :
  Turan.ex (t + 2) n (ManyParts.restricted (p + 2) 0) =
    if p = t then ManyParts.turan (t + 2) (t + 2) (n - 1) + (t + 1) * ManyParts.diagonalAdd t (n - 1)
    else ManyParts.Balance.answer p t 0 (n - 1)
```

### t:fano · Fano 平面的精确值及同构唯一性

Paper37B.log 第 533 行，依赖 `propext`、`Classical.choice`、`Quot.sound`。

```lean
W3.Plane.fano (n : ℕ) (hn : 10 ^ 1200 ≤ n) :
  Turan.ex 3 n W3.Fano = W3.target n ∧ Turan.ex 3 n W3.Fano = W3.balanced n - (n / 2).choose 2
```

Paper37B.log 第 537 行，依赖 `propext`、`Classical.choice`、`Quot.sound`。

```lean
W3.Plane.unique {V : Type} [DecidableEq V] [Fintype V] {H : Turan.Graph V} {n : ℕ} {V' : Type} [DecidableEq V']
  [Fintype V'] {H' : Turan.Graph V'} (hn : 10 ^ 1200 ≤ n) (hv : Fintype.card V = n) (hv' : Fintype.card V' = n)
  (hu : Turan.Uniform H 3) (hu' : Turan.Uniform H' 3) (hf : W3.Fano V H) (hf' : W3.Fano V' H')
  (hl : Finset.card H = Turan.ex 3 n W3.Fano) (hl' : Finset.card H' = Turan.ex 3 n W3.Fano) :
  ∃ e, ∀ (E : Finset V), E ∈ H ↔ Finset.image (⇑e) E ∈ H'
```

### t:b33 · 三元书图的精确值、取等结构及损失

Paper37B.log 第 596 行，依赖 `propext`、`Classical.choice`、`Quot.sound`。

```lean
B3.Upper.b33 (n : ℕ) (hn : 10 ^ 1100 ≤ n) : Turan.ex 3 n B3.Book = B3.target n
```

Paper37B.log 第 601 行，依赖 `propext`、`Classical.choice`、`Quot.sound`。

```lean
B3.Upper.classification {V : Type} [DecidableEq V] [Fintype V] {H : Turan.Graph V} (hn : 10 ^ 1100 ≤ Fintype.card V)
  (hu : Turan.Uniform H 3) (hf : B3.Book V H) (hh : Finset.card H = Turan.ex 3 (Fintype.card V) B3.Book) :
  ∃ A B v T w,
    A ∪ B = Finset.univ.erase v ∧
      Disjoint A B ∧
        A.card + B.card + 1 = Fintype.card V ∧
          3 ≤ A.card ∧
            3 ≤ B.card ∧
              T ⊆ A ∧
                T.card = 3 ∧ w ∈ B ∧ B3.score A.card B.card = B3.target (Fintype.card V) ∧ H = B3.Upper.model A B v T w
```

Paper37B.log 第 597 行，依赖 `propext`、`Classical.choice`、`Quot.sound`。

```lean
B3.Upper.asymptotic (n : ℕ) (hn : 10 ^ 1100 ≤ n) :
  have Δ := Turan.ex 3 n B3.Upper.safe - Turan.ex 3 n B3.Book;
  n ^ 2 ≤ 6 * Δ + 25 * n ∧ 6 * Δ ≤ n ^ 2 + 25 * n
```

### t:bookfour · 四页书图的精确值和最优分拆

Paper37B.log 第 725 行，依赖 `propext`、`Classical.choice`、`Quot.sound`。

```lean
B4.Proof.bookfour (n : ℕ) (hn : 10 ^ 5100 ≤ n) : Turan.ex 4 n B4.Book = B4.best (n - 1)
```

Paper37B.log 第 4 行，依赖 `propext`、`Classical.choice`、`Quot.sound`。

```lean
B4.optimum (N : ℕ) (hN : 40 ≤ N) :
  ∃ a b,
    a + b = N ∧
      8 ≤ a ∧ 8 ≤ b ∧ B4.score a b = B4.best N ∧ ∀ (d : ℕ), d % 2 = N % 2 → B4.deviation N (↑a - ↑b) ≤ B4.deviation N ↑d
```

### t:b43 · 三页书图的下界、二次修正量及三次损失

Paper37B.log 第 467 行，依赖 `propext`、`Classical.choice`、`Quot.sound`。

```lean
B43.Upper.b43 (n : ℕ) (hn : B43.Upper.cutoff (B43.Upper.grow (B43.Upper.grow (10 ^ 17))) ≤ n) :
  have d := Turan.ex 4 n B43.Upper.ordinary - Turan.ex 4 n B43.Book;
  B43.target (n - 3) ≤ Turan.ex 4 n B43.Book ∧
    B43.f43 (n - 3) + n ^ 2 ≤ Turan.ex 4 n B43.Book ∧
      Turan.ex 4 n B43.Book ≤ B43.f43 (n - 3) + B43.Upper.pen (B43.Upper.grow (B43.Upper.grow (10 ^ 17))) * n ^ 2 ∧
        16 * d ≤ 3 * n ^ 3 + 100 * n ^ 2 ∧
          3 * n ^ 3 ≤ 16 * d + (16 * B43.Upper.pen (B43.Upper.grow (B43.Upper.grow (10 ^ 17))) + 100) * n ^ 2
```

### t:odd · 任意 ℓ≥2 的精确值、取等结构及渐近损失

Paper37B.log 第 435 行，依赖 `propext`、`Classical.choice`、`Quot.sound`。

```lean
OddSets.Parity.exact_odd (l n : ℕ) (hl : 2 ≤ l) (hn : OddSets.Parity.cutoff l ≤ n) :
  Turan.ex (2 * l) n (PairTriangle.restricted l) = OddSets.best l n
```

Paper37B.log 第 437 行，依赖 `propext`、`Classical.choice`、`Quot.sound`。

```lean
OddSets.Parity.equality {V : Type} [DecidableEq V] [Fintype V] {H : Turan.Graph V} {l : ℕ} (hl : 2 ≤ l)
  (hn : OddSets.Parity.cutoff l ≤ Fintype.card V) :
  Pendant.Top (2 * l) (PairTriangle.restricted l) H ↔ OddSets.Parity.exampleFamily H l
```

Paper37B.log 第 440 行，依赖 `propext`、`Classical.choice`、`Quot.sound`。

```lean
OddSets.Parity.asymptotic (l n s : ℕ) (hl : 2 ≤ l) (hs : 1 ≤ s) (hn : OddSets.Parity.bound l (7 * s) ≤ n) :
  have d := OddSets.Parity.gap l n;
  have C := (2 * l).choose l * n ^ l;
  4 * s * l.factorial * d ≤ (s + 1) * C ∧ s * C ≤ 4 * s * l.factorial * d + C
```

### t:weakwitt · 五元与六元 Witt 设计的两种限制

Paper37B.log 第 388 行，依赖 `propext`、`Classical.choice`、`Quot.sound`。

```lean
FiveTransfer.weakwitt_five (n : ℕ) (hn : 10 ^ 100 ≤ n) :
  Turan.ex 5 n (WittLift.triangleWeak 5) = Weights.best (Witt.design 11 Witt.W5) n ∧
    Turan.ex 5 n (WittLift.sigmaWeak 5) = Weights.best (Witt.design 11 Witt.W5) n
```

Paper37B.log 第 348 行，依赖 `propext`、`Classical.choice`、`Quot.sound`。

```lean
SixTransfer.weakwitt_six (n : ℕ) (hn : 10 ^ 100 ≤ n) :
  have F := Weights.best (Witt.design 12 Witt.W6) n;
  have a := Turan.ex 6 n (WittLift.sigmaWeak 6);
  have b := Turan.ex 6 n (WittLift.triangleWeak 6);
  a = b ∧ F + 396 ≤ b + 198 * n ∧ b + 198 * n ≤ F + 5647950
```

Paper37B.log 第 345 行，依赖 `propext`、`Classical.choice`、`Quot.sound`。

```lean
SixTransfer.wittformula (n : ℕ) (hn : 10 ^ 100 ≤ n) :
  Turan.ex 6 n (WittLift.triangleWeak 6) = Turan.ex 6 n (WittLift.sigmaWeak 6) ∧
    Turan.ex 6 n (WittLift.sigmaWeak 6) = WittCost.target n
```

### t:multi2 · 顶点不交副本的三条公式

Paper37B.log 第 796 行，依赖 `propext`、`Classical.choice`、`Quot.sound`。

```lean
Join.Upper.multi_plane (s n : ℕ) (hs : 0 < s) (hd : 2 ∣ s) (hn : Join.Upper.Start s ≤ n) :
  have z := n - s + 1;
  Turan.ex 3 n (Join.restricted s (s / 2 + 2) Join.plane) = Join.J 3 n (s - 1) + W3.balanced z + 3 * ((z + 1) / 2) - 8
```

Paper37B.log 第 831 行，依赖 `propext`、`Classical.choice`、`Quot.sound`。

```lean
Join.Upper.multi_43 (s n : ℕ) (hs : 0 < s) (hd : 3 ∣ s) (hn : Join.Upper.cutoff43 s B43.Upper.allowance ≤ n) :
  have z := n - s + 1;
  Turan.ex 4 n (Join.restricted s (s / 3 + 2) Join.book43) = Join.J 4 n (s - 1) + B43.f43 z + 13 * z - 69
```

Paper37B.log 第 816 行，依赖 `propext`、`Classical.choice`、`Quot.sound`。

```lean
Join.Upper.multi_44 (s n : ℕ) (hs : 0 < s) (hd : 3 ∣ s) (hn : Join.Upper.Start s ≤ n) :
  Turan.ex 4 n (Join.restricted s (s / 3 + 2) Join.book44) = Join.J 4 n s + Turan.ex 4 (n - s) B4.Book
```

### p:wittformula · 两种六元限制的有限修正公式

同一入口 `SixTransfer.wittformula` 的类型见上文 `t:weakwitt`。

### p:pend · 五类禁图的逐次悬挂扩张

Paper37B.log 第 108 行，依赖 `propext`、`Classical.choice`、`Quot.sound`。

```lean
Pendant.pend_fano (n : ℕ) (D : Pendant.Shape) (h : Pendant.Extension Pendant.fano 3 D)
  (hn : 100 * (Pendant.order D + 1) + 100 ≤ n) :
  Pendant.Preserved 3 n (Pendant.Free D) (Pendant.Free Pendant.fano) ∧
    Pendant.Preserved 3 n (Pendant.weak D) (Pendant.weak Pendant.fano)
```

Paper37B.log 第 124 行，依赖 `propext`、`Classical.choice`、`Quot.sound`。

```lean
Pendant.pend_book (n : ℕ) (D : Pendant.Shape) (h : Pendant.Extension Pendant.book 3 D)
  (hn : 10 ^ 12 * (Pendant.order D + 2) ≤ n) :
  Pendant.Preserved 3 n (Pendant.Free D) (Pendant.Free Pendant.book) ∧
    Pendant.Preserved 3 n (Pendant.weak D) (Pendant.weak Pendant.book)
```

Paper37B.log 第 77 行，依赖 `propext`、`Classical.choice`、`Quot.sound`。

```lean
Pendant.pend (n l : ℕ) (hl : 2 ≤ l) (F : Pendant.Shape) (h : Pendant.Extension (Pendant.triangle l) (2 * l) F)
  (hn : Pendant.cutoff l F ≤ n) :
  Pendant.Preserved (2 * l) n (Pendant.Free F) (Pendant.Free (Pendant.triangle l)) ∧
    Pendant.Preserved (2 * l) n (Pendant.weak F) (PairTriangle.restricted l)
```

Paper37B.log 第 163 行，依赖 `propext`、`Classical.choice`、`Quot.sound`。

```lean
Paint.pend_generalized (n p : ℕ) (hp : p = 3 ∨ p = 4) (F : Pendant.Shape)
  (h : Pendant.Extension (Generalized.pattern p) (p + 2) F) (hn : 10 ^ 120 * (Pendant.order F + 2) ≤ n) :
  Pendant.Preserved (p + 2) n (Pendant.Free F) (Pendant.Free (Generalized.pattern p)) ∧
    Pendant.Preserved (p + 2) n (Pendant.weak F) (Pendant.weak (Generalized.pattern p))
```

## 第一篇的一般核心结论

t:exp 按原文保留普通极值等式、稳定性及核心顶点度数的假设。Lean 用任意正整数 M 的误差界表示渐近式。把损失除以实数 (n/k)^(r−1) 后，与常数 C 的差在绝对值上至多 1/M，只要 n 足够大。

t:exexact 的构造下界覆盖所有线性核心。参数 p=k−2、t=r−2。原文列出的三种构造均已验证。

### GeneralExtension.leading_loss_scaled

[Paper37ACores.lean](Paper37ACores.lean#L1977) 第 1977 行，完整类型来自 Paper37ACores.log 第 64 行。

```lean
GeneralExtension.leading_loss_scaled {W : Type} [Fintype W] [DecidableEq W] {J : Turan.Graph W} {a b p : W} {k t : ℕ}
  (hP : GeneralExtension.CorePair J k t a b) (hA : Faces.deg J {p} ≤ 1) (ht : 1 ≤ t) (hk : t + 2 ≤ k)
  (hOrd : GeneralExtension.TuranEventually J k t) (hSt : PartiteEdit.Stable (GeneralExtension.forbid J) k t) (M : ℕ) :
  0 < M →
    ∃ N,
      ∀ n ≥ N,
        have d :=
          Turan.ex (t + 2) n (GeneralExtension.forbid J) - Turan.ex (t + 2) n (GeneralExtension.restrictedCopy J);
        M * (k ^ (t + 1) * d) ≤ M * ManyParts.rate k t * n ^ (t + 1) + n ^ (t + 1) ∧
          M * ManyParts.rate k t * n ^ (t + 1) ≤ M * (k ^ (t + 1) * d) + n ^ (t + 1)
```

### GeneralExtension.linear_candidate_lower

[Paper37ACores.lean](Paper37ACores.lean#L2026) 第 2026 行，完整类型来自 Paper37ACores.log 第 74 行。

```lean
GeneralExtension.linear_candidate_lower {W : Type} [Fintype W] [DecidableEq W] {J : Turan.Graph W} {p t n : ℕ}
  (w : Fin (p + 2) → ℕ) (l r : Fin (p + 2)) (hJ : GeneralExtension.linearCore J) (hW : Fintype.card W = p + 3)
  (ht : 1 ≤ t) (hp : t < p) (hne : l ≠ r) (hw : ∀ (i : Fin (p + 2)), 2 ≤ w i) (hn : ∑ i, w i + 1 = n)
  {Reps₁ Reps₂ : Finset (Fin (p + 2))} (hR₁ : Reps₁ ⊆ ManyParts.Balance.sides l r) (h₁ : Reps₁.card = 1)
  (hR₂ : Reps₂ ⊆ ManyParts.Balance.sides l r) (h₂ : Reps₂.card = t) :
  ManyParts.Balance.main w (ManyParts.Balance.sides l r) t +
      ManyParts.Balance.reward 1 t (w r) (w l) (ManyParts.Balance.sides l r) w Reps₁ Reps₂ ∅ ≤
    Turan.ex (t + 2) n (GeneralExtension.restrictedCopy J)
```

### GeneralExtension.linear_formula_lower

[Paper37ACores.lean](Paper37ACores.lean#L2058) 第 2058 行，完整类型来自 Paper37ACores.log 第 82 行。

```lean
GeneralExtension.linear_formula_lower {W : Type} [Fintype W] [DecidableEq W] {J : Turan.Graph W} {p t n : ℕ}
  (hJ : GeneralExtension.linearCore J) (hW : Fintype.card W = p + 3) (ht : 1 ≤ t) (hp : t < p)
  (hn : 2 * (p + 2) + 1 ≤ n) :
  ManyParts.Balance.answer p t 1 (n - 1) ≤ Turan.ex (t + 2) n (GeneralExtension.restrictedCopy J)
```


## 第一篇引言的图论结论

在独立模块 Paper37Graphs 中，普通 Turán 极值和同构唯一性使用固定版本 Mathlib 的图论结论。Brouwer 限制下的上界和取等构造均逐步核验。两类书图精确式均给出显式充分大阈值。奇圈的精确极值式使用原文的 q≥2 与 n≥318q。下界由三角形与平衡完全二部图共用一个顶点给出，上界使用最大度顶点及禁用定长路径的估计。

- 普通 Turán 数及取等同构见 [Paper37Graphs.lean](Paper37Graphs.lean#L25) 第 25 行及 Paper37Graphs.log 第 1 行。
- Brouwer 受限极值见 [Paper37Graphs.lean](Paper37Graphs.lean#L1270) 第 1270 行及 Paper37Graphs.log 第 6 行。
- 团大小至少为三的书图见 [Paper37Graphs.lean](Paper37Graphs.lean#L2352) 第 2352 行及 Paper37Graphs.log 第 15 行。
- 以边为脊的书图见 [Paper37Graphs.lean](Paper37Graphs.lean#L2367) 第 2367 行及 Paper37Graphs.log 第 19 行。
- 奇圈构造下界见 [Paper37Graphs.lean](Paper37Graphs.lean#L2561) 第 2561 行及 Paper37Graphs.log 第 24 行。
- 奇圈上界见 [Paper37Graphs.lean](Paper37Graphs.lean#L3856) 第 3856 行及 Paper37Graphs.log 第 26 行。
- 奇圈精确极值式见 [Paper37Graphs.lean](Paper37Graphs.lean#L3910) 第 3910 行及 Paper37Graphs.log 第 29 行。

第一篇的一般线性核心等价表示见 GeneralExtension.linear_problem_eq。当 k≤2r−3 时，非空线性核心至多一条边，GeneralExtension.exact_linear_small 给出精确值。

## 第一篇 t:exexact 的一般线性核心

[exact_linear_eventually](Paper37ACores.lean#L5521) 位于 Paper37ACores.lean 第 5521 行。其类型见 Paper37ACores.log 第 188 行，保留原文的普通 Turán 等式、稳定性、线性及两个不相邻顶点的度数条件。参数 p=k−2、t=r−2。结论是充分大 n 时原文三个候选构造取最大值所给出的精确极值。

```lean
GeneralExtension.exact_linear_eventually {W : Type} [Fintype W] [DecidableEq W] {J : Turan.Graph W} {a b : W} {p t : ℕ}
  (hJ : Turan.Uniform J (t + 2)) (hLin : GeneralExtension.linearCore J) (hNE : Finset.Nonempty J)
  (hW : Fintype.card W = p + 3) (ht : 1 ≤ t) (hp : t < p) (hab : a ≠ b) (hSep : ∀ E ∈ J, ¬{a, b} ⊆ E)
  (hA : Faces.deg J {a} ≤ 1) (hB : Faces.deg J {b} ≤ 1) (hOrd : GeneralExtension.TuranEventually J (p + 2) t)
  (hSt : PartiteEdit.Stable (GeneralExtension.forbid J) (p + 2) t) :
  ∃ N, ∀ n ≥ N, Turan.ex (t + 2) n (GeneralExtension.restrictedCopy J) = ManyParts.Balance.answer p t 1 (n - 1)
```
