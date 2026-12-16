# Manuel Lopez 추측 6.1의 반례

[추측 원문](https://github.com/jmanuellb/erdos-635-lean/blob/4d13b854fa881343206737f6724e6ecfdefc695f/note/note.md#L198)에서 모든 양의 정수 t, N에 대해 제시한 등식이 거짓임을 증명한다.

```text
t = 10^32
N = 523091811282223396869343721638232937860429880070403784704
M(t,N) > ⌈N/2⌉ + α(G[F_t(N)])
```

## AI 사용 내역

OpenAI Codex가 반례를 구성하고 Python 탐색 코드와 Lean 증명, 문서를 작성했다. 저장소 소유자에 따르면 이 Codex 세션에서 사용한 모델은 **아스트라 6.3(Astra 6.3)**이다. Lean 증명 검증에는 AI 서비스가 필요하지 않다.

## 가장 빠른 검증

Lean 4.34.1 또는 4.37.0에서 다음 명령을 실행한다. 외부 패키지는 필요 없다.

```sh
lean Lopez61.lean
```

- `Lopez61.not_conjecture61`은 추측의 부정을 증명한다.
- `Lopez61.direct_counterexample`은 그래프나 최댓값을 따로 정의하지 않고 산술 조건과 중복 없는 목록으로 같은 반례를 표현한다.
- `bash verify.sh --fresh`는 빈 환경에서 의존 선언까지 커널로 다시 확인한다.
- Linux용 Lean 4.37.0에서 `bash verify.sh --cross`는 위 두 정리와 의존 선언을 내보내 여섯 검사기를 개별 실행한다. 각 실행 기록은 verification.txt에 있다.

## Mathlib을 사용한 별도 증명과 확장 정리

```sh
cd Lopez
bash verify.sh --fetch --fresh
```

Lean 4.34.1과 Mathlib v4.34.1을 사용한다. 처음에는 Git과 인터넷 연결이 필요하다. 의존 파일이 이미 있으면 --fetch를 생략할 수 있다. 프로젝트 소스와 버전 잠금 파일을 수록했다.

- `Lopez.not_conjecture61`과 `Lopez.direct_counterexample`은 유한집합으로 반례를 증명한다.
- `Lopez.linear_gap`은 어떤 양의 정수 a, b에 대해 (ka,kb)에서 실제 최댓값과 추측값의 차이가 모든 양의 정수 k에 대해 k 이상임을 증명한다.
- `Lopez.interval_gap`은 양의 길이를 갖는 특정 구간에 t/N이 속하면 충분히 큰 N에서 차이가 적어도 ⌊N/d⌋임을 증명한다. d는 고정된 양의 정수다.
- `Lopez.all_large_thresholds`와 `Lopez.all_large_lengths`는 각각 충분히 큰 모든 t와 충분히 큰 모든 N에 대해 다른 변수를 적절히 선택하면 반례가 존재함을 증명한다.

## 범위와 출처

원문 1절과 5절의 정의를 따랐다. 고정된 t에 관한 점근식과 t = 2인 특수 경우는 이 반증의 범위에서 제외된다. [Volokitin의 후속 연구](https://github.com/jeckside/erdos-635/blob/102e7f237264d8af61888486222612282bebdc93/README.md)는 로그 차수와 정확한 등식의 범위를 구분한다. 최초 반증 여부는 확인되지 않았다.

두 증명의 결론에서 확인한 공리는 propext, Classical.choice, Quot.sound 세 개다. sorry, native_decide, 추가 공리 선언은 사용하지 않았다.

## 발견 과정과 최소 반례 탐색

[영문 README](README.md) · [발견 과정과 탐색 범위](search/README.md) · [탐색 코드](search/triples.py)

짝수 세 개의 홀수 이웃을 두 개로 겹치도록 놓고, 각 짝수에 들어가는 2의 지수 세 개를 탐색했다. 기존 N 이하에서 가능한 지수 조합 6,644,672개를 조사한 결과, F 전체에 이웃이 없는 이 방식에서는 (61, 67, 62)만 통과했다. 이 탐색은 Python으로 수행했다. 모든 방식에 걸친 최소 N은 미해결이다.

기존 세 수와 제외할 두 홀수를 고정하면 t를 15479362044417857045715362943950까지 낮출 수 있다. [Thresholds.lean](Thresholds.lean)은 이 교환 방식이 성립하는 정확한 범위와 그 범위 전체의 반례를 증명한다. 저장소 최상위에서 `bash search/check-range.sh`로 검증할 수 있다.
