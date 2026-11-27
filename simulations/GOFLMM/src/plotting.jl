


"The paths of the `k`th smoothing scale of a process (grey) and the observed process (black)."
function plot_procs(procs::Process{T}, k::Integer=1; opts...) where {T}
    W = paths(procs, k)
    p = plot(procs.y, W; legend=false, color=:gray, opts...)
    return plot!(p, procs.y, W[:, 1]; color=:black)
end
