# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Four-column king-array counts in Hardin’s OEIS A233164

## Original statement

    For each positive integer $n$, let $a(n)$ count the $n\times 4$ arrays with entries in $\{0,\ldots,7\}$ that satisfy the following conditions.
    
    - The top-left entry is $0$.
    - Entries in cells adjacent horizontally, vertically, or along either diagonal are distinct and do not sum to $7$.
    - Read the rows from top to bottom and each row from left to right. Every occurrence of $2$, $3$, $4$, $5$ or $6$ has a $1$ strictly earlier in this order. Every occurrence of $3$, $4$ or $5$ has a $2$ strictly earlier, and every occurrence of $4$ has a $3$ strictly earlier.
    
    Are all of the following true for these counts?
    
    - $a(1)=11$, $a(2)=64$ and $a(3)=1280$.
    - For every natural number $n>1$,
      $$a(n)=4^{2n-3}(2^n+12).$$
    - For every natural number $n>3$, the following equality holds in $\mathbb{Z}$.
      $$a(n)=48a(n-1)-512a(n-2).$$
    - With the convention $a(0)=0$, the following identity holds in $\mathbb{Q}[[X]]$.
      $$\sum_{n\ge 0} a(n)X^n=\frac{X(11-464X+3840X^2)}{(1-16X)(1-32X)}.$$
      The denominator has constant term $1$, so the quotient uses its formal inverse.

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A233164 (5 December 2013). Colin Barker’s closed-form and generating-function conjectures are dated 9 October 2018 in FORMULA.

## Definitions and assumptions

    The array has free boundaries, with no adjacency across opposite edges. Colours may be absent. Count each array satisfying the stated conditions once, with no further identification under relabelling.

## Source attribution

Authors: R. H. Hardin, Colin Barker

Location: OEIS A233164, sequence description, initial terms and OFFSET 1,1. FORMULA, the line marked “Empirical” and the two conjectures attributed to Colin Barker on 9 October 2018.

R. H. Hardin created the counting sequence. Colin Barker contributed the closed-form and generating-function conjectures. The empirical recurrence appears on a separate, unattributed line. TrureTuring’s cited theorem proves the full conjunction for the literal strict-precedence count.

Previous manuscript commit: `c5d95d5267840630439a153d54a956b5c85f45f6`

## 中文题面

对每个正整数 $n$，令 $a(n)$ 为满足以下条件的 $n\times 4$ 数组的个数，数组元素均取自 $\{0,\ldots,7\}$。

- 左上角元素为 $0$。
- 横向、纵向或沿任一对角线方向相邻的两个格子，元素互不相同且和不等于 $7$。
- 按从上到下逐行、每行从左到右的顺序读取数组。每次出现 $2$、$3$、$4$、$5$ 或 $6$ 时，其严格前方至少出现过一个 $1$。每次出现 $3$、$4$ 或 $5$ 时，其严格前方至少出现过一个 $2$。每次出现 $4$ 时，其严格前方至少出现过一个 $3$。

这些计数是否同时满足以下各项？

- $a(1)=11$、$a(2)=64$、$a(3)=1280$。
- 对每个自然数 $n>1$，有
  $$a(n)=4^{2n-3}(2^n+12).$$
- 对每个自然数 $n>3$，下式在整数环 $\mathbb{Z}$ 中成立。
  $$a(n)=48a(n-1)-512a(n-2).$$
- 约定 $a(0)=0$，下式在形式幂级数环 $\mathbb{Q}[[X]]$ 中成立。
  $$\sum_{n\ge 0} a(n)X^n=\frac{X(11-464X+3840X^2)}{(1-16X)(1-32X)}.$$
  分母的常数项为 $1$，商用分母的形式逆元定义。
